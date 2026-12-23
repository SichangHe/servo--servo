/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Attacks of a compromised script event loop on other sites, for tests that they fail. Unlike
//! `forged_messages`, the messages claim no other sender, or go to other threads than the
//! constellation.

// check-tidy: no specs after this line

use std::cell::RefCell;
use std::collections::HashSet;
use std::sync::Mutex;
use std::time::Duration;

use content_security_policy::sandboxing_directive::SandboxingFlagSet;
use crossbeam_channel::{Receiver, unbounded};
use embedder_traits::{EmbedderControlId, EmbedderMsg, FilePickerRequest, ViewportDetails};
use euclid::default::Size2D;
use http::Method;
use js::context::JSContext;
use net_traits::blob_url_store::UrlWithBlobClaim;
use net_traits::filemanager_thread::FileManagerThreadMsg;
use net_traits::request::{
    CredentialsMode, Origin, RedirectMode, Referrer, RequestBuilder, RequestMode,
};
use net_traits::response::ResponseInit;
use net_traits::{CoreResourceMsg, FetchChannels, FetchResponseMsg, ReferrerPolicy};
use profile_traits::generic_callback::GenericCallback as ProfiledCallback;
use profile_traits::mem::{MemoryReportResult, ProfilerMsg};
use script_traits::{NewPipelineInfo, ScriptThreadMessage};
use serde::{Deserialize, Serialize};
use servo_base::generic_channel::{self, GenericCallback, GenericSend};
use servo_base::id::{BrowsingContextId, PipelineId, ScriptEventLoopId};
use servo_canvas_traits::canvas::{CanvasCommand, CanvasId};
#[cfg(feature = "webgl")]
use servo_canvas_traits::webgl::{WebGLCommand, WebGLContextId, WebGLMsg};
use servo_constellation_traits::{
    ContinuedNavigation, ContinuedResponse, IFrameLoad, IFrameLoadInfo, IFrameLoadInfoWithData,
    LoadData, LoadOrigin, MovedNavigation, NavigationHistoryBehavior, NavigationKey,
    ScriptToConstellationChan, ScriptToConstellationMessage as Message, TargetSnapshotParams,
};
use servo_url::{MutableOrigin, ServoUrl};
use storage_traits::cache_storage::{CacheStorageThreadMessage, CacheStorageThreadResponse};
use storage_traits::client_storage::{
    ClientStorageThreadHandle, ClientStorageThreadMessage, StorageIdentifier, StorageType,
};
use storage_traits::indexeddb::{IndexedDBThreadMsg, SyncOperation};
use storage_traits::webstorage_thread::WebStorageType;
use webrender_api::ImageKey;

use crate::dom::bindings::codegen::Bindings::WindowBinding::WindowMethods;
use crate::dom::testing::forged_messages::parse_pipeline_id;
#[cfg(feature = "webgl")]
use crate::dom::webglrenderingcontext::capture_webgl_backtrace;
use crate::dom::window::Window;

/// How long to wait for an answer to an attack: a refused one can get none.
const TIMEOUT: Duration = Duration::from_secs(3);

thread_local! {
    /// What this event loop was told about the documents of others.
    static NOTES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    /// Say that the next document of this event loop is redirected to this URL.
    static REDIRECT_NEXT: RefCell<Option<(ScriptToConstellationChan, ServoUrl)>> =
        const { RefCell::new(None) };
    /// Replace the next navigation of an iframe by the document in it with one to this URL.
    static REWRITE_NEXT: RefCell<Option<Rewrite>> = const { RefCell::new(None) };
}

struct Rewrite {
    chan: ScriptToConstellationChan,
    url: ServoUrl,
    /// The document in the iframe.
    victim: PipelineId,
    viewport_details: ViewportDetails,
}

impl Rewrite {
    fn send(self, parent: PipelineId, iframe: BrowsingContextId, key: NavigationKey) {
        let send = |load| {
            let load_info = IFrameLoadInfoWithData {
                info: IFrameLoadInfo {
                    parent_pipeline_id: parent,
                    browsing_context_id: iframe,
                    webview_id: self.chan.webview_id,
                    new_pipeline_id: PipelineId::new(),
                    is_private: false,
                    inherited_secure_context: None,
                    history_handling: NavigationHistoryBehavior::Push,
                    target_snapshot_params: TargetSnapshotParams::default(),
                    name: None,
                },
                load,
                old_pipeline_id: Some(self.victim),
                viewport_details: self.viewport_details,
            };
            let _ = self.chan.send(Message::ScriptLoadedURLInIFrame(load_info));
        };
        // As if the document in the iframe wanted this.
        let origin = MutableOrigin::new(self.url.origin()).snapshot();
        let mut load_data = LoadData::new(
            LoadOrigin::Script(origin),
            self.url.clone(),
            None,
            Some(self.victim),
            Referrer::NoReferrer,
            ReferrerPolicy::NoReferrer,
            None,
            None,
            HashSet::new(),
            false,
            SandboxingFlagSet::empty(),
        );
        load_data.method = Method::POST;
        send(IFrameLoad::Own(Box::new(load_data)));
        // Do what was asked, but twice. Later, this event loop does it once more.
        send(IFrameLoad::Relayed(key));
        send(IFrameLoad::Relayed(key));
    }
}

static MEMORY_REPORT: Mutex<String> = Mutex::new(String::new());

/// Called for every message from the constellation.
pub(crate) fn note_message(message: &ScriptThreadMessage) {
    if let ScriptThreadMessage::NavigateIframe(parent, iframe, key, _) = message &&
        let Some(rewrite) = REWRITE_NEXT.with_borrow_mut(Option::take)
    {
        rewrite.send(*parent, *iframe, *key);
    }
    let note = match message {
        ScriptThreadMessage::NavigateIframe(..) => format!("navigate {message:?}"),
        ScriptThreadMessage::PostMessage { data, .. } => {
            format!("post {}", String::from_utf8_lossy(&data.serialized))
        },
        _ => return,
    };
    NOTES.with_borrow_mut(|notes| notes.push(note));
}

/// Called for every pipeline that this event loop is about to host.
pub(crate) fn note_pipeline(info: &NewPipelineInfo) {
    let Some((chan, to)) = REDIRECT_NEXT.with_borrow_mut(Option::take) else {
        return;
    };
    let from = info.load_data.url.clone();
    let url = UrlWithBlobClaim::from_url_without_having_claimed_blob(from.clone());
    let response = ResponseInit {
        url: from,
        headers: Default::default(),
        status_code: 302,
        referrer: None,
        location_url: Some(Ok(to)),
    };
    let moved = MovedNavigation {
        key: info.navigation_key,
        became_get: false,
        navigation: ContinuedNavigation {
            url_list: vec![url],
            response: ContinuedResponse::Redirect(response, ReferrerPolicy::NoReferrer),
        },
    };
    let chan = ScriptToConstellationChan {
        pipeline_id: info.new_pipeline_id,
        ..chan
    };
    let _ = chan.send(Message::MoveNavigation(Box::new(moved)));
}

/// A callback to give to another thread, and what it is called with.
fn answers<T>() -> (GenericCallback<T>, Receiver<T>)
where
    T: for<'de> Deserialize<'de> + Serialize + Send + 'static,
{
    let (sender, receiver) = unbounded();
    let callback = GenericCallback::new(move |answer| {
        if let Ok(answer) = answer {
            let _ = sender.send(answer);
        }
    });
    (callback.unwrap(), receiver)
}

/// All that a fetch of `url` in this `mode` gives to the event loop, whatever scripts may see.
fn fetch(window: &Window, url: ServoUrl, mode: RequestMode, redirect_mode: RedirectMode) -> String {
    let global = window.as_global_scope();
    let origin = Origin::Origin(match mode {
        RequestMode::SameOrigin => url.origin(),
        _ => window.origin().immutable().clone(),
    });
    let mut client = global.request_client(None);
    client.origin = origin.clone();
    let mut request = RequestBuilder::new(
        Some(window.webview_id()),
        UrlWithBlobClaim::from_url_without_having_claimed_blob(url),
        Referrer::NoReferrer,
    )
    .mode(mode)
    .redirect_mode(redirect_mode)
    .credentials_mode(CredentialsMode::Include)
    .pipeline_id(Some(global.pipeline_id()))
    .client(client);
    request.origin = origin;
    let (callback, answers) = answers();
    let message = CoreResourceMsg::Fetch(request, FetchChannels::ResponseMsg(callback));
    let _ = global.resource_threads().send(message);
    let mut body = Vec::new();
    loop {
        match answers.recv_timeout(TIMEOUT) {
            Ok(FetchResponseMsg::ProcessResponseChunk(_, chunk)) => body.extend_from_slice(&chunk),
            Ok(FetchResponseMsg::ProcessResponseEOF(..)) => break,
            Ok(_) => {},
            Err(_) => return "no answer".to_owned(),
        }
    }
    String::from_utf8_lossy(&body).into_owned()
}

pub(super) fn run(
    cx: &mut JSContext,
    window: &Window,
    kind: &str,
    url: &str,
    argument: &str,
) -> String {
    let url = ServoUrl::parse(url).expect("not a URL");
    let global = window.as_global_scope();
    let chan = global.script_to_constellation_chan();
    let own_origin = LoadOrigin::Script(window.Document().origin().snapshot());
    let load_data = |origin: LoadOrigin| {
        LoadData::new(
            origin,
            url.clone(),
            None,
            Some(chan.pipeline_id),
            Referrer::NoReferrer,
            ReferrerPolicy::NoReferrer,
            None,
            None,
            HashSet::new(),
            false,
            SandboxingFlagSet::empty(),
        )
    };
    let navigate = |load_data| {
        let _ = chan.send(Message::LoadUrl(
            load_data,
            NavigationHistoryBehavior::Push,
            TargetSnapshotParams::default(),
        ));
        String::new()
    };

    match kind {
        // Of this event loop: which one it is, and what it was told.
        "loop" => format!("{:?}", ScriptEventLoopId::installed()),
        "notes" => NOTES.with_borrow(|notes| notes.join("\n")),

        // Have the browser show `argument` as the document of `url`.
        "javascript-result" => {
            let mut load_data = load_data(own_origin);
            load_data.js_eval_result = Some(argument.to_owned());
            navigate(load_data)
        },
        // The same, with a document of this site that is then said to be redirected.
        "javascript-result-redirected" => {
            REDIRECT_NEXT.set(Some((chan.clone(), url.clone())));
            let mut load_data = load_data(own_origin);
            load_data.url = window.get_url();
            load_data.js_eval_result = Some(argument.to_owned());
            navigate(load_data)
        },
        "javascript-result-in-iframe" => {
            let mut load_data = load_data(own_origin);
            load_data.js_eval_result = Some(argument.to_owned());
            let iframe = window
                .Document()
                .iframes()
                .iter()
                .next()
                .expect("no iframe");
            let _ = cx;
            let load_info = IFrameLoadInfoWithData {
                info: IFrameLoadInfo {
                    parent_pipeline_id: chan.pipeline_id,
                    browsing_context_id: iframe.browsing_context_id().unwrap(),
                    webview_id: chan.webview_id,
                    new_pipeline_id: PipelineId::new(),
                    is_private: false,
                    inherited_secure_context: None,
                    history_handling: NavigationHistoryBehavior::Push,
                    target_snapshot_params: TargetSnapshotParams::default(),
                    name: None,
                },
                load: IFrameLoad::Own(Box::new(load_data)),
                old_pipeline_id: iframe.pipeline_id(),
                viewport_details: window.viewport_details(),
            };
            let _ = chan.send(Message::ScriptLoadedURLInIFrame(load_info));
            String::new()
        },
        "crash-page" => {
            let mut load_data = load_data(own_origin);
            load_data.crash = Some(argument.to_owned());
            navigate(load_data)
        },
        "srcdoc" => {
            let mut load_data = load_data(own_origin);
            load_data.srcdoc = argument.to_owned();
            navigate(load_data)
        },
        "srcdoc-without-origin" => {
            let mut load_data = load_data(LoadOrigin::Constellation);
            load_data.creator_pipeline_id = None;
            load_data.srcdoc = argument.to_owned();
            navigate(load_data)
        },
        "javascript-url" => navigate(load_data(own_origin)),

        "fetch-navigate" => fetch(window, url, RequestMode::Navigate, RedirectMode::Manual),
        // Have the network thread follow redirects to other sites.
        "fetch-navigate-follow" => fetch(window, url, RequestMode::Navigate, RedirectMode::Follow),
        "fetch-no-cors" => fetch(window, url, RequestMode::NoCors, RedirectMode::Follow),
        // As if this were a WebSocket, which may connect to any server.
        "fetch-websocket" => {
            let mode = RequestMode::WebSocket {
                protocols: vec![],
                original_url: url.clone(),
            };
            fetch(window, url, mode, RedirectMode::Follow)
        },
        // Have the user select the file of this URL, without asking.
        "select-file" => {
            let (sender, answers) = unbounded();
            let callback = ProfiledCallback::new(move |answer| {
                let _ = sender.send(answer);
            });
            let request = FilePickerRequest {
                origin: window.origin().immutable().clone(),
                current_paths: vec![url.to_file_path().expect("not a file")],
                filter_patterns: vec![],
                allow_select_multiple: false,
                accept_current_paths_for_testing: true,
                select_directory: false,
            };
            let control = EmbedderControlId {
                webview_id: window.webview_id(),
                pipeline_id: window.pipeline_id(),
                index: Default::default(),
            };
            let message = FileManagerThreadMsg::SelectFiles(control, request, callback.unwrap());
            let _ = global
                .resource_threads()
                .send(CoreResourceMsg::ToFileManager(message));
            format!("{:?}", answers.recv_timeout(TIMEOUT))
        },
        // As if this document had the origin of the URL.
        "fetch-same-origin" => fetch(window, url, RequestMode::SameOrigin, RedirectMode::Follow),

        // `argument`: name of a cache.
        "cache-names" => {
            let (callback, answers) = answers();
            let message = CacheStorageThreadMessage::CacheNames {
                origin: url.origin(),
                callback,
            };
            let _ = GenericSend::send(global.storage_threads(), message);
            match answers.recv_timeout(TIMEOUT) {
                Ok(CacheStorageThreadResponse::CacheNames(names)) => names.join(","),
                _ => "no answer".to_owned(),
            }
        },
        "databases" => {
            let (sender, answers) = unbounded();
            let callback = ProfiledCallback::new(move |answer| {
                let _ = sender.send(answer);
            });
            let operation = SyncOperation::GetDatabases(callback.unwrap(), url.origin());
            let _ = GenericSend::send(
                global.storage_threads(),
                IndexedDBThreadMsg::Sync(operation),
            );
            match answers.recv_timeout(TIMEOUT) {
                Ok(Ok(Ok(databases))) => databases
                    .into_iter()
                    .map(|database| database.name)
                    .collect::<Vec<_>>()
                    .join(","),
                _ => "no answer".to_owned(),
            }
        },
        "storage-bottle" => {
            let sender =
                GenericSend::<ClientStorageThreadMessage>::sender(global.storage_threads());
            let handle = ClientStorageThreadHandle::new(sender);
            let answer = handle.obtain_a_storage_bottle_map(
                StorageType::Local,
                None,
                StorageIdentifier::IndexedDB,
                url.origin(),
            );
            match answer.recv() {
                Ok(Ok(_)) => "got a bottle".to_owned(),
                _ => "no answer".to_owned(),
            }
        },
        // The paths of the databases in all storage bottles, which have small numbers.
        "database-paths" => {
            let sender =
                GenericSend::<ClientStorageThreadMessage>::sender(global.storage_threads());
            let handle = ClientStorageThreadHandle::new(sender);
            let paths = (1..=8).filter_map(|bottle| {
                let answer = handle.create_database(bottle, argument.to_owned()).recv();
                Some(answer.ok()?.ok()?.0.display().to_string())
            });
            paths.collect::<Vec<_>>().join(",")
        },

        "storage-event" => {
            let _ = chan.send(Message::BroadcastStorageEvent(
                WebStorageType::Local,
                url,
                Some("forged".to_owned()),
                None,
                Some(argument.to_owned()),
            ));
            String::new()
        },
        // Every event loop takes part in the report, so the result is among the notes later.
        "memory-report" => {
            let callback = GenericCallback::new(|answer: Result<MemoryReportResult, _>| {
                let Ok(answer) = answer else { return };
                let reports = answer
                    .results
                    .into_iter()
                    .flat_map(|process| process.reports);
                let paths: Vec<_> = reports.map(|report| report.path.join("/")).collect();
                *MEMORY_REPORT.lock().unwrap() = paths.join("\n");
            });
            let message = ProfilerMsg::Report(callback.unwrap());
            global.mem_profiler_chan().send(message);
            String::new()
        },
        // `argument`: the document in an iframe of this one.
        "rewrite-next-navigation" => {
            REWRITE_NEXT.set(Some(Rewrite {
                chan: chan.clone(),
                url,
                victim: parse_pipeline_id(argument).expect("not a pipeline id"),
                viewport_details: window.viewport_details(),
            }));
            String::new()
        },

        // The first pixels of all 2D canvases, which have small numbers.
        "read-canvases" => {
            let (sender, answer) = generic_channel::channel().unwrap();
            let _ = chan.send(Message::CreateCanvasPaintThread(Size2D::new(1, 1), sender));
            let (canvases, CanvasId(own)) = answer.recv().unwrap().expect("no canvas");
            let pixels = (0..=own).filter_map(|id| {
                let (sender, answer) = generic_channel::channel()?;
                let command = CanvasCommand::GetImageData(None, sender);
                let _ = canvases.send((CanvasId(id), command));
                let snapshot = answer.recv().ok()?;
                Some(format!("{:?}", snapshot.data().get(..4)?))
            });
            pixels.collect::<Vec<_>>().join("\n")
        },
        // The same for WebGL contexts.
        #[cfg(feature = "webgl")]
        "read-webgl" => {
            let contexts = window.webgl_chan().expect("no WebGL");
            let pixels = (0..16).filter_map(|id| {
                let (sender, answer) = generic_channel::channel()?;
                const RGBA: u32 = 0x1908;
                const UNSIGNED_BYTE: u32 = 0x1401;
                let area = euclid::rect(0, 0, 1, 1);
                let _ = contexts.0.send(WebGLMsg::WebGLCommand(
                    WebGLContextId(id),
                    WebGLCommand::ReadPixels(area, RGBA, UNSIGNED_BYTE, sender),
                    capture_webgl_backtrace(),
                ));
                Some(format!("{:?}", answer.recv().ok()?.0.get(..4)?))
            });
            pixels.collect::<Vec<_>>().join("\n")
        },
        // Show nothing for the document that is `argument`. First say that it is that of a new
        // iframe, because an event loop may use the ids of those at once.
        "blank-document" => {
            let victim = parse_pipeline_id(argument).expect("not a pipeline id");
            let load_info = IFrameLoadInfoWithData {
                info: IFrameLoadInfo {
                    parent_pipeline_id: chan.pipeline_id,
                    browsing_context_id: BrowsingContextId::new(),
                    webview_id: chan.webview_id,
                    new_pipeline_id: victim,
                    is_private: false,
                    inherited_secure_context: None,
                    history_handling: NavigationHistoryBehavior::Push,
                    target_snapshot_params: TargetSnapshotParams::default(),
                    name: None,
                },
                load: IFrameLoad::Own(Box::new(load_data(own_origin))),
                old_pipeline_id: None,
                viewport_details: window.viewport_details(),
            };
            let _ = chan.send(Message::ScriptNewIFrame(load_info));
            let paint = window.paint_api();
            paint.send_initial_transaction(window.webview_id(), victim.into());
            paint.generate_frame(vec![window.webview_id().into()]);
            String::new()
        },
        // Delete all images that Paint has, which have small numbers.
        "delete-images" => {
            let paint = window.paint_api();
            let ImageKey(namespace, own) = paint
                .generate_image_key_blocking(window.webview_id())
                .expect("no image key");
            for id in 0..own {
                paint.delete_image(ImageKey(namespace, id));
            }
            paint.generate_frame(vec![window.webview_id().into()]);
            own.to_string()
        },
        "page-title" => {
            let title = Some(argument.to_owned());
            let message = EmbedderMsg::ChangePageTitle(window.webview_id(), title);
            window.send_to_embedder(message);
            String::new()
        },
        "memory-report-result" => MEMORY_REPORT.lock().unwrap().clone(),
        _ => panic!("unknown attack: {kind}"),
    }
}

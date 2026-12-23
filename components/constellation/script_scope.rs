/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! What a script event loop may tell the threads that serve all sites: the embedder, `Paint`,
//! the canvas, WebGL and font threads, the profilers and devtools.
//!
//! The ids in messages to these threads are easy to guess. So an event loop never gets the
//! original senders, but narrowed ones, which only pass on messages about what is its own: its
//! pipelines, and the ids that these threads made for it.
//!
//! The matches have no wildcards for messages, so that every new one must be considered here.

use std::sync::Arc;

#[cfg(feature = "devtools")]
use devtools_traits::ScriptToDevtoolsControlMsg;
use embedder_traits::{EmbedderMsg, ScriptToEmbedderChan};
use fonts_traits::{SystemFontServiceMessage, SystemFontServiceProxySender};
use log::{error, warn};
use paint_api::{CrossProcessPaintApi, ImageUpdate, PaintMessage};
use parking_lot::Mutex;
use profile_traits::time;
use rustc_hash::{FxHashMap, FxHashSet};
#[cfg(feature = "devtools")]
use servo_base::generic_channel::GenericCallback;
use servo_base::generic_channel::GenericSender;
use servo_base::id::{BrowsingContextId, PipelineId, WebViewId};
#[cfg(feature = "bluetooth")]
use servo_bluetooth_traits::BluetoothRequest;
use servo_canvas_traits::canvas::{CanvasCommand, CanvasId, CanvasMsg};
#[cfg(feature = "webgl")]
use servo_canvas_traits::webgl::{
    WebGLChan, WebGLContextId, WebGLMsg, WebGLMsgSender, WebGLPipeline, WebXRCommand,
};
#[cfg(feature = "webgpu")]
use webgpu_traits::{WebGPU, WebGPURequest};
use webrender_api::{FontInstanceKey, FontKey, ImageKey};

#[derive(Default)]
struct Owned {
    pipelines: FxHashMap<PipelineId, (WebViewId, BrowsingContextId)>,
    images: FxHashSet<ImageKey>,
    fonts: FxHashSet<FontKey>,
    font_instances: FxHashSet<FontInstanceKey>,
    canvases: FxHashSet<CanvasId>,
    #[cfg(feature = "webgl")]
    webgl_contexts: FxHashSet<WebGLContextId>,
}

impl Owned {
    /// The event loop has or had a document in this webview.
    fn webview(&self, id: WebViewId) -> bool {
        self.pipelines.values().any(|(webview, _)| *webview == id)
    }

    /// The same for a top-level document.
    fn top_level(&self, id: WebViewId) -> bool {
        self.pipelines
            .values()
            .any(|(webview, context)| *webview == id && *context == id)
    }

    fn pipeline(&self, id: PipelineId) -> bool {
        self.pipelines.contains_key(&id)
    }

    fn pipeline_in(&self, webview_id: WebViewId, id: PipelineId) -> bool {
        self.pipelines
            .get(&id)
            .is_some_and(|(webview, _)| *webview == webview_id)
    }

    #[cfg(feature = "devtools")]
    fn context(&self, id: BrowsingContextId) -> bool {
        self.pipelines.values().any(|(_, context)| *context == id)
    }

    fn may_tell_embedder(&self, message: &EmbedderMsg) -> bool {
        match message {
            EmbedderMsg::ChangePageTitle(webview, _) |
            EmbedderMsg::SetFavicon(webview, _) |
            EmbedderMsg::NotifyLoadStatusChanged(webview, _) => self.top_level(*webview),
            EmbedderMsg::Status(webview, _) |
            EmbedderMsg::MoveTo(webview, _) |
            EmbedderMsg::ResizeTo(webview, _) |
            EmbedderMsg::ShowSimpleDialog(webview, _) |
            EmbedderMsg::AllowProtocolHandlerRequest(webview, ..) |
            EmbedderMsg::AllowUnload(webview, _) |
            EmbedderMsg::ClearClipboard(webview) |
            EmbedderMsg::GetClipboardText(webview, _) |
            EmbedderMsg::SetClipboardText(webview, _) |
            EmbedderMsg::SetCursor(webview, _) |
            EmbedderMsg::GetWindowRect(webview, _) |
            EmbedderMsg::GetScreenMetrics(webview, _) |
            EmbedderMsg::NotifyFullscreenStateChanged(webview, _) |
            EmbedderMsg::PromptPermission(webview, ..) |
            EmbedderMsg::RequestPermission(webview, ..) |
            EmbedderMsg::RequestGeolocationPosition(webview, ..) |
            EmbedderMsg::InputEventsHandled(webview, _) |
            EmbedderMsg::AccessibilityTreeUpdate(webview, ..) => self.webview(*webview),
            #[cfg(feature = "gamepad")]
            EmbedderMsg::PlayGamepadHapticEffect(webview, ..) |
            EmbedderMsg::StopGamepadHapticEffect(webview, ..) => self.webview(*webview),
            // Workers have none.
            EmbedderMsg::ShowNotification(webview, _) |
            EmbedderMsg::ShowConsoleApiMessage(webview, ..) => {
                webview.is_none_or(|webview| self.webview(webview))
            },
            EmbedderMsg::StartGeolocationWatch(id, ..) | EmbedderMsg::StopGeolocationWatch(id) => {
                self.pipeline_in(id.webview_id, id.pipeline_id)
            },
            EmbedderMsg::ShowEmbedderControl(id, ..) | EmbedderMsg::HideEmbedderControl(id) => {
                self.pipeline_in(id.webview_id, id.pipeline_id)
            },
            // Of the bluetooth and devtools threads.
            EmbedderMsg::GetSelectedBluetoothDevice(..) |
            EmbedderMsg::OnDevtoolsStarted(..) |
            EmbedderMsg::RequestDevtoolsConnection(..) => false,
        }
    }

    fn may_update_images(&mut self, updates: &[ImageUpdate]) -> bool {
        let all_own = updates.iter().all(|update| match update {
            ImageUpdate::AddImage(key, ..) |
            ImageUpdate::DeleteImage(key) |
            ImageUpdate::UpdateImage(key, ..) |
            ImageUpdate::UpdateImageForAnimation(key, _) => self.images.contains(key),
        });
        if all_own {
            for update in updates {
                if let ImageUpdate::DeleteImage(key) = update {
                    self.images.remove(key);
                }
            }
        }
        all_own
    }

    fn may_tell_paint(&mut self, message: &PaintMessage) -> bool {
        match message {
            PaintMessage::SendInitialTransaction(webview, pipeline) => {
                self.pipeline_in(*webview, (*pipeline).into())
            },
            PaintMessage::ScrollNodeByDelta(webview, pipeline, _, scroll_id) => {
                self.pipeline_in(*webview, (*pipeline).into()) && scroll_id.1 == *pipeline
            },
            // `Paint` compares the pipeline with the one in the display list.
            PaintMessage::SendDisplayList {
                webview_id,
                pipeline_id,
                ..
            } |
            PaintMessage::UpdateEpoch {
                webview_id,
                pipeline_id,
                ..
            } |
            PaintMessage::GenerateImageKeysForPipeline(webview_id, pipeline_id) |
            PaintMessage::DelayNewFrameForCanvas(webview_id, pipeline_id, ..) => {
                self.pipeline_in(*webview_id, *pipeline_id)
            },
            PaintMessage::ScrollViewportByDelta(webview, _) |
            PaintMessage::Viewport(webview, _) => self.top_level(*webview),
            // The latter gives the event loop a new key.
            PaintMessage::GenerateFrame(_) | PaintMessage::GenerateImageKey(..) => true,
            PaintMessage::UpdateImages(_, updates) => self.may_update_images(updates),
            PaintMessage::AddFont(_, font, ..) => self.fonts.contains(font),
            PaintMessage::AddFontInstance(_, instance, font, ..) => {
                self.font_instances.contains(instance) && self.fonts.contains(font)
            },
            PaintMessage::RemoveFonts(_, fonts, instances) => {
                fonts.iter().all(|font| self.fonts.contains(font)) &&
                    instances
                        .iter()
                        .all(|instance| self.font_instances.contains(instance))
            },
            // Of the constellation, the font service, the memory profiler and `Paint` itself.
            PaintMessage::ChangeRunningAnimationsState(..) |
            PaintMessage::SetFrameTreeForWebView(..) |
            PaintMessage::SetThrottled(..) |
            PaintMessage::NewWebRenderFrameReady(..) |
            PaintMessage::PipelineExited(..) |
            PaintMessage::GenerateFontKeys(..) |
            PaintMessage::AddSystemFont(..) |
            PaintMessage::CollectMemoryReport(..) |
            PaintMessage::ScreenshotReadinessReponse(..) => false,
        }
    }

    fn may_draw(&mut self, (canvas, command): &CanvasMsg) -> bool {
        if !self.canvases.contains(canvas) {
            return false;
        }
        match command {
            CanvasCommand::SetImageKey(key) => self.images.contains(key),
            CanvasCommand::DrawImageInOther(other, ..) => self.canvases.contains(other),
            CanvasCommand::Destroy => self.canvases.remove(canvas),
            // These name nothing but the canvas.
            _ => true,
        }
    }

    #[cfg(feature = "webgl")]
    fn may_tell_webgl(&mut self, message: &WebGLMsg) -> bool {
        let contexts = &self.webgl_contexts;
        match message {
            // Gives the event loop a new context.
            WebGLMsg::CreateContext(..) => true,
            WebGLMsg::SetImageKey(context, key) => {
                contexts.contains(context) && self.images.contains(key)
            },
            WebGLMsg::ResizeContext(context, ..) | WebGLMsg::WebGLCommand(context, ..) => {
                contexts.contains(context)
            },
            WebGLMsg::RemoveContext(context) => self.webgl_contexts.remove(context),
            WebGLMsg::SwapBuffers(swapped, ..) => {
                swapped.iter().all(|context| contexts.contains(context))
            },
            // Layer managers are not checked.
            WebGLMsg::WebXRCommand(command) => match command {
                WebXRCommand::CreateLayerManager(_) | WebXRCommand::DestroyLayerManager(_) => true,
                WebXRCommand::CreateLayer(_, context, ..) |
                WebXRCommand::DestroyLayer(_, context, _) => contexts.contains(&(*context).into()),
                WebXRCommand::BeginFrame(_, layers, _) | WebXRCommand::EndFrame(_, layers, _) => {
                    layers
                        .iter()
                        .all(|(context, _)| contexts.contains(&(*context).into()))
                },
            },
            WebGLMsg::FinishedRenderingToContext(..) |
            WebGLMsg::ClearPainterResources(..) |
            WebGLMsg::Exit => false,
        }
    }

    #[cfg(feature = "devtools")]
    fn may_tell_devtools(&self, message: &ScriptToDevtoolsControlMsg) -> bool {
        use ScriptToDevtoolsControlMsg as Message;
        match message {
            Message::NewGlobal((context, pipeline, _, webview), ..) => {
                self.pipelines.get(pipeline) == Some(&(*webview, *context))
            },
            Message::Navigate(context, _) => self.context(*context),
            Message::ConsoleAPI(pipeline, ..) |
            Message::ClearConsole(pipeline, _) |
            Message::ReportCSSError(pipeline, _) |
            Message::ReportPageError(pipeline, _) |
            Message::TitleChanged(pipeline, _) |
            Message::CreateSourceActor(_, pipeline, _) |
            Message::UpdateSourceContent(pipeline, _) |
            Message::DomMutation(pipeline, _) |
            Message::DebuggerPause(pipeline, ..) |
            Message::CreateFrameActor(_, pipeline, _) => self.pipeline(*pipeline),
            // The latter two make new objects. Actor names are not checked.
            Message::FramerateTick(..) |
            Message::CreateObjectActor(..) |
            Message::CreateEnvironmentActor(..) => true,
        }
    }
}

/// What belongs to one script event loop, or to the shared or service workers of one origin.
#[derive(Clone, Default)]
pub(crate) struct ScriptScope(Arc<Mutex<Owned>>);

impl ScriptScope {
    pub(crate) fn add_pipeline(
        &self,
        pipeline_id: PipelineId,
        webview_id: WebViewId,
        browsing_context_id: BrowsingContextId,
    ) {
        let context = (webview_id, browsing_context_id);
        self.0.lock().pipelines.insert(pipeline_id, context);
    }

    pub(crate) fn add_images(&self, keys: &[ImageKey]) {
        self.0.lock().images.extend(keys);
    }

    /// Pass on the messages that `is_allowed`.
    fn check<T: std::fmt::Debug>(
        &self,
        message: T,
        is_allowed: impl FnOnce(&mut Owned, &T) -> bool,
    ) -> Option<T> {
        if is_allowed(&mut self.0.lock(), &message) {
            return Some(message);
        }
        warn!("Refused {message:?} from script");
        None
    }

    /// The sender of an answer with a new id. It is noted before the event loop learns it.
    fn note<T, F>(&self, answer: GenericSender<T>, note: F) -> GenericSender<T>
    where
        T: serde::Serialize + for<'de> serde::Deserialize<'de> + Send + 'static,
        F: Fn(&mut Owned, &T) + Send + Sync + 'static,
    {
        let scope = self.clone();
        answer.narrowed(move |id| {
            note(&mut scope.0.lock(), &id);
            Some(id)
        })
    }

    pub(crate) fn embedder(&self, sender: &ScriptToEmbedderChan) -> ScriptToEmbedderChan {
        let scope = self.clone();
        sender.narrowed(move |message| {
            scope.check(message, |owned, message| owned.may_tell_embedder(message))
        })
    }

    pub(crate) fn paint(&self, api: &CrossProcessPaintApi) -> CrossProcessPaintApi {
        let scope = self.clone();
        api.narrowed(move |message| {
            let message = scope.check(message, |owned, message| owned.may_tell_paint(message))?;
            Some(match message {
                PaintMessage::GenerateImageKey(webview_id, answer) => {
                    let note = |owned: &mut Owned, key: &ImageKey| {
                        owned.images.insert(*key);
                    };
                    PaintMessage::GenerateImageKey(webview_id, scope.note(answer, note))
                },
                message => message,
            })
        })
    }

    pub(crate) fn fonts(
        &self,
        sender: SystemFontServiceProxySender,
    ) -> SystemFontServiceProxySender {
        use SystemFontServiceMessage as Message;
        let scope = self.clone();
        SystemFontServiceProxySender(sender.0.narrowed(move |message| match message {
            Message::GetFontKey(painter_id, answer) => {
                let note = |owned: &mut Owned, key: &FontKey| {
                    owned.fonts.insert(*key);
                };
                Some(Message::GetFontKey(painter_id, scope.note(answer, note)))
            },
            Message::GetFontInstanceKey(painter_id, answer) => {
                let note = |owned: &mut Owned, key: &FontInstanceKey| {
                    owned.font_instances.insert(*key);
                };
                let answer = scope.note(answer, note);
                Some(Message::GetFontInstanceKey(painter_id, answer))
            },
            // About fonts of the system, which all may use.
            message @ (Message::GetFontTemplates(..) |
            Message::GetFontInstance(..) |
            Message::PrefetchFontKeys(..) |
            Message::Ping) => Some(message),
            Message::CollectMemoryReport(..) | Message::Exit(..) => {
                warn!("Refused message from script to the font service");
                None
            },
        }))
    }

    /// Only for reporting times. Others could learn which URLs are open.
    pub(crate) fn time_profiler(&self, sender: &time::ProfilerChan) -> time::ProfilerChan {
        time::ProfilerChan(sender.0.as_ref().map(|sender| {
            sender.narrowed(|message| match message {
                time::ProfilerMsg::Time(..) | time::ProfilerMsg::BlockedLayoutQuery(..) => {
                    Some(message)
                },
                time::ProfilerMsg::Get(..) |
                time::ProfilerMsg::Print |
                time::ProfilerMsg::Exit(..) => {
                    warn!("Refused message from script to the time profiler");
                    None
                },
            })
        }))
    }

    /// The sender for a new canvas.
    pub(crate) fn canvas(
        &self,
        id: CanvasId,
        sender: &GenericSender<CanvasMsg>,
    ) -> GenericSender<CanvasMsg> {
        self.0.lock().canvases.insert(id);
        let scope = self.clone();
        sender.narrowed(move |message| {
            if scope.0.lock().may_draw(&message) {
                return Some(message);
            }
            warn!("Refused a command from script to {:?}", message.0);
            None
        })
    }

    #[cfg(feature = "webgl")]
    pub(crate) fn webgl(&self, sender: &WebGLPipeline) -> WebGLPipeline {
        WebGLPipeline(self.webgl_chan(&sender.channel()))
    }

    #[cfg(feature = "webgl")]
    fn webgl_chan(&self, sender: &WebGLChan) -> WebGLChan {
        let scope = self.clone();
        let original = Mutex::new(sender.clone());
        WebGLChan(sender.0.narrowed(move |message| {
            let message = scope.check(message, |owned, message| owned.may_tell_webgl(message))?;
            Some(match message {
                WebGLMsg::CreateContext(painter_id, version, size, attributes, answer) => {
                    // The answer has a sender, too.
                    let (scope, original) = (scope.clone(), Mutex::new(original.lock().clone()));
                    let answer = answer.narrowed(move |answer| {
                        Some(answer.map(|mut context| {
                            let id = context.sender.context_id();
                            scope.0.lock().webgl_contexts.insert(id);
                            let sender = scope.webgl_chan(&original.lock());
                            context.sender = WebGLMsgSender::new(id, sender);
                            context
                        }))
                    });
                    WebGLMsg::CreateContext(painter_id, version, size, attributes, answer)
                },
                message => message,
            })
        }))
    }

    /// The GPU thread of the site of this event loop. The ids of GPU objects are not checked.
    #[cfg(feature = "webgpu")]
    pub(crate) fn webgpu(&self, sender: &WebGPU) -> WebGPU {
        let scope = self.clone();
        WebGPU(sender.0.narrowed(move |message| {
            let is_allowed = match &message {
                WebGPURequest::SetImageKey { image_key, .. } => {
                    scope.0.lock().images.contains(image_key)
                },
                WebGPURequest::Exit(..) => false,
                _ => true,
            };
            if !is_allowed {
                warn!("Refused message from script to WebGPU");
            }
            is_allowed.then_some(message)
        }))
    }

    #[cfg(feature = "bluetooth")]
    pub(crate) fn bluetooth(
        &self,
        sender: &GenericSender<BluetoothRequest>,
    ) -> GenericSender<BluetoothRequest> {
        sender.narrowed(|message| (!matches!(message, BluetoothRequest::Exit)).then_some(message))
    }

    #[cfg(feature = "devtools")]
    pub(crate) fn devtools(
        &self,
        sender: &GenericCallback<ScriptToDevtoolsControlMsg>,
    ) -> Option<GenericCallback<ScriptToDevtoolsControlMsg>> {
        let scope = self.clone();
        sender
            .narrowed(move |message| {
                if scope.0.lock().may_tell_devtools(&message) {
                    return Some(message);
                }
                warn!("Refused message from script to devtools");
                None
            })
            .inspect_err(|error| error!("Could not create a devtools channel: {error}"))
            .ok()
    }
}

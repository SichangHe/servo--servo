/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! What a compromised script event loop could send to the constellation, for tests of what the
//! constellation refuses.

// check-tidy: no specs after this line

use std::collections::HashSet;

use content_security_policy::sandboxing_directive::SandboxingFlagSet;
use js::context::JSContext;
use js::jsval::Int32Value;
use net_traits::ReferrerPolicy;
use net_traits::request::Referrer;
use rustc_hash::FxHashMap;
use servo_base::generic_channel::{self, GenericCallback};
use servo_base::id::{
    BroadcastChannelRouterId, BrowsingContextId, HistoryStateId, Index, MessagePortId,
    MessagePortRouterId, PipelineId, PipelineNamespaceId,
};
use servo_constellation_traits::{
    BroadcastChannelMsg, LoadData, LoadOrigin, MessagePortMsg, NavigationHistoryBehavior,
    PortMessageTask, PortTransferInfo, ScriptToConstellationMessage as Message,
    StructuredSerializedData, TargetSnapshotParams,
};
use servo_url::{ImmutableOrigin, MutableOrigin, ServoUrl};

use crate::dom::bindings::structuredclone;
use crate::dom::window::Window;

/// Whose id is in the message itself, next to its payload.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Source {
    Own,
    Victim,
}

/// `(namespace,index)`, as in the `Debug` output of a [`PipelineId`].
pub(super) fn parse_pipeline_id(id: &str) -> Option<PipelineId> {
    let (namespace, index) = id.strip_prefix('(')?.strip_suffix(')')?.split_once(',')?;
    Some(PipelineId {
        namespace_id: PipelineNamespaceId(namespace.parse().ok()?),
        index: Index::new(index.parse().ok()?).ok()?,
    })
}

fn number(cx: &mut JSContext, value: i32) -> StructuredSerializedData {
    rooted!(&in(cx) let value = Int32Value(value));
    structuredclone::write(cx, value.handle(), None).expect("numbers can be cloned")
}

/// Send messages of one `kind` which name `victim`, the pipeline of the top-level document of
/// `window`'s page in another event loop, whose URL has the origin of `url`.
pub(super) fn send(
    cx: &mut JSContext,
    window: &Window,
    kind: &str,
    victim: &str,
    url: &str,
    source: Source,
) {
    let victim = parse_pipeline_id(victim).expect("not a pipeline id");
    let url = ServoUrl::parse(url).expect("not a URL");
    let origin = url.origin();
    let top: BrowsingContextId = window.window_proxy().top().browsing_context_id();
    let chan = window.as_global_scope().script_to_constellation_chan();
    let envelope = match source {
        Source::Own => chan.pipeline_id,
        Source::Victim => victim,
    };
    let send = |message| {
        let _ = chan.sender.send((chan.webview_id, envelope, message));
    };

    match kind {
        "navigate" | "navigate-with-referrer" => send(Message::LoadUrl(
            LoadData::new(
                LoadOrigin::Script(match kind {
                    "navigate" => MutableOrigin::new(origin).snapshot(),
                    _ => window.origin().snapshot(),
                }),
                url.clone(),
                None,
                Some(victim),
                Referrer::ReferrerUrl(url),
                ReferrerPolicy::UnsafeUrl,
                None,
                None,
                HashSet::new(),
                false,
                SandboxingFlagSet::empty(),
            ),
            NavigationHistoryBehavior::Push,
            TargetSnapshotParams::default(),
        )),
        "state" => {
            send(Message::TitleChanged(victim, "forged".to_owned()));
            if source == Source::Victim {
                send(Message::PushHistoryState(
                    HistoryStateId::new(),
                    url.clone(),
                ));
                send(Message::NavigatedToFragment(
                    url.clone(),
                    NavigationHistoryBehavior::Push,
                ));
                send(Message::SetFinalUrl(url, false));
            }
        },
        "exit" => match source {
            Source::Own => {
                let (sender, receiver) = generic_channel::channel().unwrap();
                send(Message::RemoveIFrame(top, sender));
                let _ = receiver.recv();
                send(Message::DiscardTopLevelBrowsingContext);
            },
            Source::Victim => {
                send(Message::AbortLoadUrl);
                send(Message::DiscardDocument);
                send(Message::PipelineExited);
            },
        },
        "post" => {
            send(Message::PostMessage {
                target: top,
                source: victim,
                target_origin: None,
                source_origin: origin.clone(),
                data: number(cx, 1),
            });
            if source == Source::Own {
                send(Message::PostMessage {
                    target: top,
                    source: chan.pipeline_id,
                    target_origin: None,
                    source_origin: origin.clone(),
                    data: number(cx, 2),
                });
            }
            send_broadcast(cx, &send, origin);
        },
        "ports" => send_port_messages(cx, &send, origin),
        _ => panic!("unknown kind of message: {kind}"),
    }
}

fn send_broadcast(cx: &mut JSContext, send: &impl Fn(Message), origin: ImmutableOrigin) {
    let router = BroadcastChannelRouterId::new();
    let callback = GenericCallback::new(|_| {}).unwrap();
    send(Message::NewBroadcastChannelRouter(
        router,
        callback,
        origin.clone(),
    ));
    send(Message::ScheduleBroadcast(
        router,
        BroadcastChannelMsg {
            origin,
            channel_name: "channel".to_owned(),
            data: number(cx, 3),
        },
    ));
}

/// Take, close and send to the ports that threads of other event loops made first: ids are easy
/// to guess.
fn send_port_messages(cx: &mut JSContext, send: &impl Fn(Message), origin: ImmutableOrigin) {
    let router = MessagePortRouterId::new();
    let callback = || GenericCallback::<MessagePortMsg>::new(|_| {}).unwrap();
    send(Message::NewMessagePortRouter(router, callback()));
    let ids = (0..16).flat_map(|namespace| (1..=4).map(move |index| (namespace, index)));
    for (namespace, index) in ids {
        let namespace_id = PipelineNamespaceId(namespace);
        if namespace_id == router.namespace_id {
            continue;
        }
        let port = MessagePortId {
            namespace_id,
            index: Index::new(index).unwrap(),
        };
        let victim_router = MessagePortRouterId {
            namespace_id,
            index: Index::new(index).unwrap(),
        };
        send(Message::RerouteMessagePort(
            port,
            PortMessageTask {
                origin: origin.clone(),
                data: number(cx, 4),
            },
        ));
        send(Message::MessagePortShipped(port));
        send(Message::CompleteMessagePortTransfer(router, vec![port]));
        send(Message::MessagePortTransferResult(
            Some(router),
            vec![port],
            FxHashMap::from_iter([(
                port,
                PortTransferInfo {
                    port_message_queue: Default::default(),
                    disentangled: true,
                },
            )]),
        ));
        send(Message::EntanglePorts(port, port));
        send(Message::DisentanglePorts(port, None));
        send(Message::NewMessagePortRouter(victim_router, callback()));
        send(Message::RemoveMessagePortRouter(victim_router));
    }
}

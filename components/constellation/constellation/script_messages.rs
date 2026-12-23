/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Which messages from script the constellation acts on.
//!
//! Every script event loop, and the shared and the service workers of each origin, have their
//! own sender, which stamps what they send with their [`ScriptEventLoopId`]. The pipeline and
//! webview ids in a message are chosen by the thread that sends it, so they are only claims.
//! [`Constellation::script_message_claims`] reduces a message to the claims it makes, and the
//! verified `isolation_core::ScriptSenders` decides whether the sender may make them.

use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

use content_security_policy::sandboxing_directive::SandboxingFlagSet;
use crossbeam_channel::Sender;
use embedder_traits::{JavaScriptEvaluationId, WakeLockType};
use isolation_core::{
    Claim, LoadContent, LoadTarget, MessageClass, PortHolders, PortSender, ScriptSenders,
    SourceFacts,
};
use layout_api::ScriptThreadFactory;
use log::{error, warn};
use net_traits::pub_domains::{Site, origin_registered_domain_name, registered_domain_name};
use net_traits::request::Referrer;
use rustc_hash::FxHashMap;
use servo_base::generic_channel::{GenericCallback, SendError};
use servo_base::id::{
    BroadcastChannelRouterId, BrowsingContextId, MessagePortId, MessagePortRouterId, PipelineId,
    PipelineNamespaceId, ScriptEventLoopId, WebViewId, WorkerId,
};
use servo_config::pref;
use servo_constellation_traits::{
    HistoryTraversalSource, IFrameLoad, IFrameLoadInfo, IFrameLoadInfoWithData, JobError,
    JobResult, LoadData, LoadOrigin, MessagePortImpl, NavigationKey, PortMessageTask,
    ScriptToConstellationMessage, ScriptToConstellationSender, ServiceWorkerAlgorithm,
    ServiceWorkerAlgorithmResult, ServiceWorkerManagerFactory, SharedWorkerClientMessage,
    StructuredSerializedData, TargetSnapshotParams,
};
use servo_url::{Host, ImmutableOrigin, ServoUrl};

use super::Constellation;
use crate::known_load::{Author, KnownLoad, content_of_script_load};
use crate::script_scope::{ScriptScope, ScriptScopes};

/// A message and the sender whose channel it arrived on; `None` when that channel closed.
pub(super) type StampedScriptMessage = (
    ScriptEventLoopId,
    Option<(WebViewId, PipelineId, ScriptToConstellationMessage)>,
);

/// Of the browsing context groups. Only compared while the group is alive.
type GroupAddress = usize;

type ScriptClaim =
    Claim<ScriptEventLoopId, PipelineId, PipelineNamespaceId, Host, GroupAddress, ImmutableOrigin>;

/// Enough for the navigations of one iframe that can be under way at a time.
const MAX_RELAYED_NAVIGATIONS: usize = 8;

/// A navigation of an iframe by the document in it. The event loop of the parent, which may be
/// of another site, is only told the key.
pub(super) struct RelayedNavigation {
    key: NavigationKey,
    pub(super) load_data: KnownLoad,
    pub(super) target_snapshot_params: TargetSnapshotParams,
}

/// What the constellation knows about the senders and about the ids that only they may use.
pub(super) struct ScriptMessageState {
    senders: ScriptSenders<
        ScriptEventLoopId,
        PipelineId,
        PipelineNamespaceId,
        (WebViewId, BrowsingContextId),
    >,
    /// What the senders may name in messages to other threads than the constellation.
    scopes: ScriptScopes,
    ports: PortHolders<ScriptEventLoopId, MessagePortId>,
    port_routers: FxHashMap<MessagePortRouterId, ScriptEventLoopId>,
    broadcast_routers: FxHashMap<BroadcastChannelRouterId, ScriptEventLoopId>,
    /// Origin of shared and service workers.
    worker_origins: HashMap<ScriptEventLoopId, ImmutableOrigin>,
    /// Event loops of the documents that use the service workers of one origin. A service worker
    /// sends to them directly, so what it ships is delivered to all of them.
    service_worker_clients: HashMap<ScriptEventLoopId, HashSet<ScriptEventLoopId>>,
    evaluations: HashMap<JavaScriptEvaluationId, ScriptEventLoopId>,
    relayed_navigations: FxHashMap<BrowsingContextId, VecDeque<RelayedNavigation>>,
    screen_wake_locks: HashMap<ScriptEventLoopId, u32>,
}

impl Default for ScriptMessageState {
    fn default() -> Self {
        Self {
            senders: ScriptSenders::new(),
            scopes: Default::default(),
            ports: PortHolders::new(),
            port_routers: Default::default(),
            broadcast_routers: Default::default(),
            worker_origins: Default::default(),
            service_worker_clients: Default::default(),
            evaluations: Default::default(),
            relayed_navigations: Default::default(),
            screen_wake_locks: Default::default(),
        }
    }
}

/// Tells the constellation when the last copy of a sender is gone.
struct ChannelEnd {
    id: ScriptEventLoopId,
    constellation: Sender<StampedScriptMessage>,
}

impl Drop for ChannelEnd {
    fn drop(&mut self) {
        let _ = self.constellation.send((self.id, None));
    }
}

/// All flags that a document was sandboxed with when it was loaded.
fn sandboxing_flags(load_data: &KnownLoad) -> SandboxingFlagSet {
    let snapshot = load_data.target_snapshot_params.sandboxing_flags;
    load_data.creation_sandboxing_flag_set.union(snapshot)
}

/// Whether a document may read local files.
pub(super) fn reads_files(load_data: &KnownLoad) -> bool {
    let is_sandboxed = sandboxing_flags(load_data)
        .contains(SandboxingFlagSet::SANDBOXED_ORIGIN_BROWSING_CONTEXT_FLAG);
    load_data.reads_files() && !is_sandboxed
}

fn referrer_url(referrer: &Referrer) -> Option<&ServoUrl> {
    match referrer {
        Referrer::NoReferrer => None,
        Referrer::Client(url) | Referrer::ReferrerUrl(url) => Some(url),
    }
}

/// All ports in a message, including those in messages that a port in it has buffered.
fn ports_in(data: &StructuredSerializedData) -> Vec<MessagePortId> {
    let mut ids = Vec::new();
    let mut pending = vec![data];
    while let Some(data) = pending.pop() {
        let ports = data.ports.iter().flatten();
        let streams = data.transform_streams.iter().flatten();
        let streams = streams.flat_map(|(id, stream)| {
            [
                (id, &stream.readable.1),
                (&stream.readable.0, &stream.readable.1),
                (&stream.writable.0, &stream.writable.1),
            ]
        });
        for (id, port) in ports.chain(streams) {
            ids.extend([*id, *port.message_port_id()]);
            pending.extend(port.buffered_tasks().map(|task| &task.data));
        }
    }
    ids
}

fn ports_in_tasks<'a>(tasks: impl IntoIterator<Item = &'a PortMessageTask>) -> Vec<MessagePortId> {
    tasks
        .into_iter()
        .flat_map(|task| ports_in(&task.data))
        .collect()
}

fn port_and_buffered(port: &MessagePortImpl) -> Vec<MessagePortId> {
    let mut ports = ports_in_tasks(port.buffered_tasks());
    ports.push(*port.message_port_id());
    ports
}

/// Ports that a message moves to another event loop.
fn shipped_ports(message: &ScriptToConstellationMessage) -> Vec<MessagePortId> {
    match message {
        ScriptToConstellationMessage::PostMessage { data, .. } => ports_in(data),
        ScriptToConstellationMessage::ForwardDOMMessage(message, _) => ports_in(&message.data),
        ScriptToConstellationMessage::RerouteMessagePort(_, task) => ports_in(&task.data),
        ScriptToConstellationMessage::ConnectSharedWorker(request) => {
            port_and_buffered(&request.port)
        },
        // Buffered messages that go on to where the port is now.
        ScriptToConstellationMessage::MessagePortTransferResult(_, _, failed) => {
            ports_in_tasks(failed.values().flat_map(|info| &info.port_message_queue))
        },
        _ => vec![],
    }
}

/// Answer a message that was refused, if its sender waits for an answer.
pub(super) fn refuse_script_message(message: ScriptToConstellationMessage) {
    use ScriptToConstellationMessage as Message;
    let sent = match message {
        Message::GetTopForBrowsingContext(_, reply) => reply.send(None),
        Message::GetBrowsingContextInfo(_, reply) => reply.send(None),
        Message::GetChildBrowsingContextCount(_, reply) => reply.send(0),
        Message::GetChildBrowsingContextId(_, _, reply) => reply.send(None),
        Message::GetDocumentOrigin(_, reply) => reply.send(None),
        Message::GetDocumentOriginDetails(_, reply) => reply.send(None),
        Message::IsCurrentlyFullyActive(_, reply) => reply.send(false),
        Message::JointSessionHistoryLength(reply) => reply.send(1),
        Message::RemoveIFrame(_, reply) => reply.send(vec![]),
        Message::CreateAuxiliaryWebView(request) => request.response_sender.send(None),
        Message::CreateCanvasPaintThread(_, reply) => reply.send(None),
        #[cfg(feature = "webgpu")]
        Message::RequestAdapter(reply, ..) => reply.send(None),
        #[cfg(feature = "webgpu")]
        Message::GetWebGPUChan(reply) => reply.send(None),
        Message::ConnectSharedWorker(request) => {
            request.reply.send(SharedWorkerClientMessage::Error)
        },
        Message::ServiceWorkerAlgorithm(algorithm) => match algorithm {
            ServiceWorkerAlgorithm::StartRegister(job) |
            ServiceWorkerAlgorithm::Unregister(job) => {
                job.client
                    .send(ServiceWorkerAlgorithmResult::Job(JobResult::RejectPromise(
                        JobError::SecurityError,
                    )))
            },
            ServiceWorkerAlgorithm::MatchServiceWorkerRegistration { result_handler, .. } => {
                result_handler
                    .send(ServiceWorkerAlgorithmResult::MatchServiceWorkerRegistration(None))
            },
        },
        _ => Ok(()),
    };
    if let Err(error) = sent {
        warn!("Failed to answer a refused message: {error}");
    }
}

impl<STF: ScriptThreadFactory, SWF: ServiceWorkerManagerFactory> Constellation<STF, SWF> {
    /// Make a sender whose messages are stamped with `id`. It runs in the thread that sends, so
    /// messages of different senders arrive in the order in which they were sent.
    fn stamped_script_sender(
        &mut self,
        id: ScriptEventLoopId,
    ) -> Result<ScriptToConstellationSender, SendError> {
        let end = ChannelEnd {
            id,
            constellation: self.script_sender.clone(),
        };
        let scope = self.add_script_scope(id);
        GenericCallback::new(move |message| match message {
            Ok(message) => {
                if let (webview_id, _, ScriptToConstellationMessage::ScriptNewIFrame(load_info)) =
                    &message
                {
                    let info = &load_info.info;
                    scope.expect_pipeline(
                        info.new_pipeline_id,
                        *webview_id,
                        info.browsing_context_id,
                    );
                }
                let _ = end.constellation.send((end.id, Some(message)));
            },
            Err(error) => error!("Deserialization failed ({error})."),
        })
    }

    /// The sender of a new script event loop, whose main thread makes ids in `namespace`.
    pub(crate) fn add_script_event_loop(
        &mut self,
        id: ScriptEventLoopId,
        namespace: PipelineNamespaceId,
    ) -> Result<ScriptToConstellationSender, SendError> {
        let sender = self.stamped_script_sender(id)?;
        let state = &mut self.script_messages;
        if !state.senders.add_sender(id, false) || !state.senders.add_namespace(id, namespace) {
            error!("Event loop {id:?} already exists");
        }
        Ok(sender)
    }

    /// The scope for the other senders of a new script event loop or workers.
    pub(crate) fn add_script_scope(&mut self, id: ScriptEventLoopId) -> ScriptScope {
        self.script_messages.scopes.add(id)
    }

    pub(crate) fn script_scope(&self, id: ScriptEventLoopId) -> ScriptScope {
        self.script_messages.scopes.get(id)
    }

    /// The sender that all shared or all service workers of one manager use.
    pub(super) fn add_worker_sender(
        &mut self,
        id: ScriptEventLoopId,
        origin: ImmutableOrigin,
    ) -> Result<ScriptToConstellationSender, SendError> {
        let sender = self.stamped_script_sender(id)?;
        let state = &mut self.script_messages;
        if !state.senders.add_sender(id, true) {
            error!("Workers {id:?} already exist");
        }
        state.worker_origins.insert(id, origin);
        Ok(sender)
    }

    /// The document of `pipeline_id` uses the workers `id`, which may now name it as the source
    /// of what they send.
    pub(super) fn add_worker_client(
        &mut self,
        id: ScriptEventLoopId,
        pipeline_id: PipelineId,
        is_service_worker: bool,
    ) {
        let senders = &mut self.script_messages.senders;
        let Some(home) = senders.home(pipeline_id).copied() else {
            return;
        };
        senders.add_client(id, pipeline_id, home.context);
        if is_service_worker {
            let clients = &mut self.script_messages.service_worker_clients;
            clients.entry(id).or_default().insert(home.event_loop);
        }
    }

    /// Threads of `sender` make ids in a new namespace.
    pub(super) fn new_namespace_for_script(
        &mut self,
        sender: ScriptEventLoopId,
    ) -> PipelineNamespaceId {
        let namespace = self.next_pipeline_namespace_id();
        self.script_messages
            .senders
            .add_namespace(sender, namespace);
        namespace
    }

    /// Record that `pipeline_id` lives in `event_loop`. False if it already lives somewhere.
    #[must_use]
    pub(super) fn add_pipeline_home(
        &mut self,
        event_loop: ScriptEventLoopId,
        pipeline_id: PipelineId,
        webview_id: WebViewId,
        browsing_context_id: BrowsingContextId,
    ) -> bool {
        let added = self.script_messages.senders.add_pipeline(
            event_loop,
            pipeline_id,
            (webview_id, browsing_context_id),
        );
        if !added {
            error!("{pipeline_id}: Pipeline already exists");
        } else {
            let scopes = &self.script_messages.scopes;
            scopes.add_pipeline(event_loop, pipeline_id, webview_id, browsing_context_id);
        }
        added
    }

    /// The webview that a pipeline was made in.
    pub(super) fn webview_of_pipeline(&self, pipeline_id: PipelineId) -> Option<WebViewId> {
        let home = self.script_messages.senders.home(pipeline_id)?;
        Some(home.context.0)
    }

    /// Keep a navigation of an iframe until the event loop of the parent document sends back
    /// the key.
    pub(super) fn add_relayed_navigation(
        &mut self,
        browsing_context_id: BrowsingContextId,
        load_data: KnownLoad,
        target_snapshot_params: TargetSnapshotParams,
    ) -> NavigationKey {
        let relayed = &mut self.script_messages.relayed_navigations;
        let relayed = relayed.entry(browsing_context_id).or_default();
        if relayed.len() == MAX_RELAYED_NAVIGATIONS {
            relayed.pop_front();
        }
        let key = NavigationKey::new();
        relayed.push_back(RelayedNavigation {
            key,
            load_data,
            target_snapshot_params,
        });
        key
    }

    pub(super) fn take_relayed_navigation(
        &mut self,
        browsing_context_id: BrowsingContextId,
        key: NavigationKey,
    ) -> Option<RelayedNavigation> {
        let relayed = &mut self.script_messages.relayed_navigations;
        let relayed = relayed.get_mut(&browsing_context_id)?;
        let index = relayed
            .iter()
            .position(|navigation| navigation.key == key)?;
        relayed.remove(index)
    }

    /// The origin of the document of a pipeline; `None` is opaque. Of the URL that its event
    /// loop claims, this can only be wrong within the site that the pipeline was granted.
    pub(super) fn pipeline_origin(&self, pipeline_id: PipelineId) -> Option<ImmutableOrigin> {
        let site = self.pipeline_partition(pipeline_id)?.site?;
        let pipeline = self.pipelines.get(&pipeline_id)?;
        let origin = match pipeline.url.scheme() {
            "about" => pipeline.load_data.author()?.origin.clone()?,
            _ => pipeline.url.origin(),
        };
        (origin_registered_domain_name(&origin) == Some(site)).then_some(origin)
    }

    /// Whether the document of a pipeline is a local file, or was written by one.
    pub(super) fn pipeline_reads_files(&self, pipeline_id: PipelineId) -> bool {
        self.pipelines
            .get(&pipeline_id)
            .is_some_and(|pipeline| reads_files(&pipeline.load_data))
    }

    fn author(&self, pipeline_id: PipelineId) -> Option<(Author, ServoUrl)> {
        let author = Author {
            pipeline_id: Some(pipeline_id),
            site: self
                .pipeline_partition(pipeline_id)
                .and_then(|partition| partition.site),
            origin: self.pipeline_origin(pipeline_id),
            reads_files: self.pipeline_reads_files(pipeline_id),
        };
        Some((author, self.pipelines.get(&pipeline_id)?.url.clone()))
    }

    /// What the document of `source` replaces itself with. `load_data` was admitted.
    pub(super) fn known_load_from_document(
        &self,
        source: PipelineId,
        load_data: LoadData,
    ) -> Option<KnownLoad> {
        if self.reloads_srcdoc(source, &load_data) {
            let mut known = self.refresh_load_data(source)?;
            known.reload_navigation = load_data.reload_navigation;
            return Some(known);
        }
        self.known_load(source, Some(source), LoadTarget::Itself, load_data)
    }

    /// What the document of `parent` loads in an iframe, instead of `old_pipeline_id`.
    /// `load_data` was admitted.
    pub(super) fn known_load_for_child(
        &self,
        parent: PipelineId,
        old_pipeline_id: Option<PipelineId>,
        load_data: LoadData,
    ) -> Option<KnownLoad> {
        self.known_load(parent, old_pipeline_id, LoadTarget::Child, load_data)
    }

    /// The initial about:blank of an iframe or popup of the document of `author`.
    pub(super) fn known_blank_load(
        &self,
        author: PipelineId,
        mut load_data: LoadData,
    ) -> Option<KnownLoad> {
        let content = content_of_script_load(&load_data, LoadTarget::Child, false)?;
        load_data.creator_pipeline_id = Some(author);
        matches!(content, LoadContent::Creator)
            .then(|| self.known_load(author, None, LoadTarget::Child, load_data))?
    }

    fn known_load(
        &self,
        source: PipelineId,
        replaced: Option<PipelineId>,
        target: LoadTarget,
        load_data: LoadData,
    ) -> Option<KnownLoad> {
        let reads_files = self.pipeline_reads_files(source);
        let content = content_of_script_load(&load_data, target, reads_files)?;
        let author = match content {
            LoadContent::Requested | LoadContent::Blocked => None,
            LoadContent::Creator => load_data.creator_pipeline_id,
            LoadContent::Parent => Some(source),
            LoadContent::Replaced => replaced,
        };
        let author = author.and_then(|author| self.author(author));
        KnownLoad::from_script(load_data, content, author)
    }

    /// Whether the document of `source` wants to load itself again, and is an about:srcdoc one.
    /// Only the parent may send the text of these, but the constellation has it.
    fn reloads_srcdoc(&self, source: PipelineId, load_data: &LoadData) -> bool {
        load_data.url.as_str() == "about:srcdoc" &&
            self.pipelines.get(&source).is_some_and(|pipeline| {
                pipeline.url.as_str() == "about:srcdoc" && pipeline.load_data.author().is_some()
            })
    }

    /// Unless they may escape it, popups of a sandboxed document are sandboxed, too.
    pub(super) fn sandboxing_flags_of_popup(
        &self,
        opener: PipelineId,
        load_data: &LoadData,
    ) -> SandboxingFlagSet {
        let own_flags = load_data.creation_sandboxing_flag_set;
        let opener_flags = self
            .pipelines
            .get(&opener)
            .map(|opener| sandboxing_flags(&opener.load_data))
            .filter(|flags| {
                flags.contains(
                    SandboxingFlagSet::SANDBOX_PROPOGATES_TO_AUXILIARY_BROWSING_CONTEXTS_FLAG,
                )
            });
        own_flags.union(opener_flags.unwrap_or_else(SandboxingFlagSet::empty))
    }

    pub(super) fn forget_relayed_navigations(&mut self, browsing_context_id: BrowsingContextId) {
        self.script_messages
            .relayed_navigations
            .remove(&browsing_context_id);
    }

    /// `event_loop` was asked to evaluate a script and may report the result once.
    pub(super) fn note_script_evaluation(
        &mut self,
        evaluation_id: JavaScriptEvaluationId,
        event_loop: ScriptEventLoopId,
    ) {
        self.script_messages
            .evaluations
            .insert(evaluation_id, event_loop);
    }

    /// A message with these ports is about to be sent to `event_loop`.
    pub(super) fn deliver_ports(
        &mut self,
        event_loop: ScriptEventLoopId,
        ports: Vec<MessagePortId>,
    ) {
        for port in ports {
            self.script_messages.ports.deliver(event_loop, port, false);
        }
    }

    /// The same for the messages in `tasks`, sent to a port that `router` manages.
    pub(super) fn deliver_tasks<'a>(
        &mut self,
        router: MessagePortRouterId,
        tasks: impl IntoIterator<Item = &'a PortMessageTask>,
    ) {
        if let Some(event_loop) = self.script_messages.port_routers.get(&router).copied() {
            self.deliver_ports(event_loop, ports_in_tasks(tasks));
        }
    }

    pub(super) fn deliver_message(
        &mut self,
        event_loop: ScriptEventLoopId,
        data: &StructuredSerializedData,
    ) {
        self.deliver_ports(event_loop, ports_in(data));
    }

    /// `port` is about to be sent to `event_loop` by itself, with what it has buffered.
    pub(super) fn deliver_port_transfer(
        &mut self,
        event_loop: ScriptEventLoopId,
        port: &MessagePortImpl,
    ) {
        self.deliver_ports(event_loop, port_and_buffered(port));
    }

    pub(super) fn forget_port(&mut self, port: MessagePortId) {
        self.script_messages.ports.remove(port);
    }

    /// Take or give back a screen wake lock for `sender`.
    pub(super) fn change_wake_locks(
        &mut self,
        sender: ScriptEventLoopId,
        type_: WakeLockType,
        acquire: bool,
    ) {
        let WakeLockType::Screen = type_;
        let locks = &mut self.script_messages.screen_wake_locks;
        let held = locks.entry(sender).or_default();
        if acquire {
            *held += 1;
            self.screen_wake_lock_count += 1;
            if self.screen_wake_lock_count == 1 &&
                let Err(error) = self.wake_lock_provider.acquire(type_)
            {
                warn!("Failed to acquire screen wake lock: {error}");
            }
        } else if *held > 0 {
            *held -= 1;
            self.screen_wake_lock_count -= 1;
            if self.screen_wake_lock_count == 0 &&
                let Err(error) = self.wake_lock_provider.release(type_)
            {
                warn!("Failed to release screen wake lock: {error}");
            }
        }
    }

    /// All copies of a sender are gone and its last message was handled.
    pub(super) fn handle_script_channel_closed(&mut self, sender: ScriptEventLoopId) {
        for _ in 0..self
            .script_messages
            .screen_wake_locks
            .get(&sender)
            .copied()
            .unwrap_or_default()
        {
            self.change_wake_locks(sender, WakeLockType::Screen, false);
        }
        let state = &mut self.script_messages;
        state.senders.forget(sender);
        state.scopes.remove(sender);
        state.screen_wake_locks.remove(&sender);
        state.worker_origins.remove(&sender);
        state.service_worker_clients.remove(&sender);
        for clients in state.service_worker_clients.values_mut() {
            clients.remove(&sender);
        }
        state.evaluations.retain(|_, owner| *owner != sender);
        let port_routers = &mut self.message_port_routers;
        state.port_routers.retain(|router, owner| {
            if *owner == sender {
                port_routers.remove(router);
            }
            *owner != sender
        });
        let broadcast_channels = &mut self.broadcast_channels;
        state.broadcast_routers.retain(|router, owner| {
            if *owner == sender {
                broadcast_channels.remove_broadcast_channel_router(*router);
            }
            *owner != sender
        });
    }

    fn group_of(&self, webview_id: WebViewId) -> Option<GroupAddress> {
        let group = self.browsing_context_group_for_webview_id(&webview_id)?;
        Some(Rc::as_ptr(&group) as GroupAddress)
    }

    fn reach_browsing_context(&self, id: BrowsingContextId) -> ScriptClaim {
        Claim::Reach(
            self.browsing_contexts
                .get(&id)
                .and_then(|context| self.group_of(context.webview_id)),
        )
    }

    fn reach_pipeline(&self, id: PipelineId) -> ScriptClaim {
        Claim::Reach(
            self.webview_of_pipeline(id)
                .and_then(|webview_id| self.group_of(webview_id)),
        )
    }

    /// The sender owns the iframe that contains this browsing context; if there is no such
    /// browsing context, it made up the id.
    fn owns_child(&self, id: BrowsingContextId) -> ScriptClaim {
        let Some(context) = self.browsing_contexts.get(&id) else {
            return Claim::Object(None, id.namespace_id);
        };
        match context
            .parent_pipeline_id
            .and_then(|parent| self.script_messages.senders.home(parent))
        {
            Some(home) => Claim::Object(Some(home.event_loop), id.namespace_id),
            None => Claim::Fact(false),
        }
    }

    fn owns_port_router(&self, id: MessagePortRouterId) -> ScriptClaim {
        let owner = self.script_messages.port_routers.get(&id).copied();
        Claim::Object(owner, id.namespace_id)
    }

    fn owns_broadcast_router(&self, id: BroadcastChannelRouterId) -> ScriptClaim {
        let owner = self.script_messages.broadcast_routers.get(&id).copied();
        Claim::Object(owner, id.namespace_id)
    }

    fn owns_animating_worker(&self, id: WorkerId) -> ScriptClaim {
        Claim::Owned(
            self.worker_animation_frame_providers
                .get(&id)
                .and_then(|provider| self.script_messages.senders.home(provider.pipeline_id))
                .map(|home| home.event_loop),
        )
    }

    fn may_use_ports<'a>(
        &self,
        sender: ScriptEventLoopId,
        ports: impl IntoIterator<Item = &'a MessagePortId>,
    ) -> ScriptClaim {
        let holders = &self.script_messages.ports;
        Claim::Fact(
            ports
                .into_iter()
                .all(|port| holders.may_use(sender, *port, self.message_ports.contains_key(port))),
        )
    }

    /// Whether these ports are or were in `sender`. For answers about ports that may have been
    /// sent on in the meantime; the handlers compare the state of the transfer.
    fn held_ports<'a>(
        &self,
        sender: ScriptEventLoopId,
        ports: impl IntoIterator<Item = &'a MessagePortId>,
    ) -> ScriptClaim {
        let holders = &self.script_messages.ports;
        Claim::Fact(
            ports
                .into_iter()
                .all(|port| holders.holds(sender, *port) || !self.message_ports.contains_key(port)),
        )
    }

    /// In what role `sender` may send something to `port`.
    fn port_sender(&self, sender: ScriptEventLoopId, port: MessagePortId) -> PortSender {
        let info = self.message_ports.get(&port);
        let peer = info.and_then(|info| info.entangled_with);
        let ports = &self.script_messages.ports;
        ports.may_send_to(sender, port, peer, info.is_some())
    }

    /// Claims of a message about a document that `source` wants to load instead of `replaced`.
    fn load_data_claims(
        &self,
        source: PipelineId,
        replaced: Option<PipelineId>,
        target: LoadTarget,
        load_data: &LoadData,
        claims: &mut Vec<ScriptClaim>,
    ) {
        let reads_files = self.pipeline_reads_files(source);
        match content_of_script_load(load_data, target, reads_files) {
            // The other fields are not used.
            None if matches!(target, LoadTarget::Itself) &&
                self.reloads_srcdoc(source, load_data) =>
            {
                return;
            },
            None => claims.push(Claim::Fact(false)),
            Some(LoadContent::Replaced) => claims.push(match replaced {
                Some(replaced) => Claim::Pipeline(replaced),
                None => Claim::Fact(false),
            }),
            Some(
                LoadContent::Requested |
                LoadContent::Creator |
                LoadContent::Parent |
                LoadContent::Blocked,
            ) => {},
        }
        if let Some(creator) = load_data.creator_pipeline_id {
            claims.push(Claim::Pipeline(creator));
        }
        if let LoadOrigin::Script(origin) = &load_data.load_origin {
            claims.push(origin_claim(origin.immutable()));
        }
        if let Some(url) = referrer_url(&load_data.referrer) {
            claims.push(Claim::Url(registered_domain_name(url)));
        }
        // Skips the embedder's permission.
        claims.push(Claim::Fact(
            !load_data.is_initial_about_blank || load_data.url.as_str() == "about:blank",
        ));
    }

    /// Claims of a message about a new document in an iframe.
    fn iframe_claims(&self, load_info: &IFrameLoadInfoWithData, claims: &mut Vec<ScriptClaim>) {
        let IFrameLoadInfo {
            parent_pipeline_id,
            browsing_context_id,
            new_pipeline_id,
            ..
        } = load_info.info;
        claims.push(Claim::Pipeline(parent_pipeline_id));
        claims.push(self.owns_child(browsing_context_id));
        claims.push(Claim::NewPipeline(
            new_pipeline_id,
            new_pipeline_id.namespace_id,
        ));
        claims.push(Claim::Fact(
            load_info
                .old_pipeline_id
                .and_then(|id| self.pipelines.get(&id))
                .is_none_or(|old| old.browsing_context_id == browsing_context_id),
        ));
        match &load_info.load {
            IFrameLoad::Own(load_data) => self.load_data_claims(
                parent_pipeline_id,
                load_info.old_pipeline_id,
                LoadTarget::Child,
                load_data,
                claims,
            ),
            // The handler looks the key up for this browsing context.
            IFrameLoad::Relayed(_) => {},
        }
    }

    /// What a message claims, besides its source. No wildcard: every new message must be
    /// considered here.
    fn script_message_claims(
        &self,
        sender: ScriptEventLoopId,
        source: PipelineId,
        (webview_id, browsing_context_id): (WebViewId, BrowsingContextId),
        message: &ScriptToConstellationMessage,
    ) -> Vec<ScriptClaim> {
        use ScriptToConstellationMessage as Message;
        let mut claims = Vec::new();
        match message {
            // These are about the source only, or need no source.
            Message::RegisterInterest(..) |
            Message::UnregisterInterest(..) |
            Message::ChangeRunningAnimationsState(..) |
            Message::CreateCanvasPaintThread(..) |
            Message::LoadFinished { .. } |
            Message::AbortLoadUrl |
            Message::JointSessionHistoryLength(..) |
            Message::ActivateDocument |
            Message::DiscardDocument |
            Message::PipelineExited |
            Message::RespondToScreenshotReadinessRequest(..) |
            Message::AcquireWakeLock(..) |
            Message::ReleaseWakeLock(..) |
            Message::AddTupleToUpgradeInsecureNavigationsSet(..) |
            Message::LogEntry(..) |
            Message::RequestPipelineNamespace(..) => {},
            #[cfg(feature = "webgpu")]
            Message::RequestAdapter(..) | Message::GetWebGPUChan(..) => {},

            // These also name a URL of the source document, which their handlers check against
            // its site (`pipeline_may_claim_url`) or origin, or a key that only the event loop
            // of the source knows.
            Message::NavigatedToFragment(..) |
            Message::SetFinalUrl(..) |
            Message::BroadcastStorageEvent(..) |
            Message::MoveNavigation(..) => {},
            Message::PushHistoryState(id, _) | Message::ReplaceHistoryState(id, _) => {
                // Another event loop may have made up the current id, before a reload.
                let is_current = self
                    .pipelines
                    .get(&source)
                    .is_some_and(|pipeline| pipeline.history_state_id == Some(*id));
                if !is_current {
                    claims.push(Claim::New(id.namespace_id));
                }
            },

            Message::ConnectSharedWorker(request) => {
                let creation = &request.creation;
                claims.push(origin_claim(&creation.init.origin));
                if let Some(url) = referrer_url(&creation.referrer) {
                    claims.push(Claim::Url(registered_domain_name(url)));
                }
                claims.push(Claim::TopSite(match &creation.top_level_site {
                    Some(Site::Tuple { host, .. }) => Some(host.clone()),
                    Some(Site::Opaque(..)) | None => None,
                }));
                claims.push(self.may_use_ports(sender, &shipped_ports(message)));
                claims.push(self.may_use_ports(sender, [&request.connection_id]));
            },
            Message::ServiceWorkerStateUpdateDone(_, pipeline_id) |
            Message::TitleChanged(pipeline_id, _) |
            Message::MediaSessionEvent(pipeline_id, _) => {
                claims.push(Claim::Pipeline(*pipeline_id));
            },
            Message::ServiceWorkerAlgorithm(algorithm) => {
                let storage_key = match algorithm {
                    ServiceWorkerAlgorithm::StartRegister(job) |
                    ServiceWorkerAlgorithm::Unregister(job) => &job.storage_key,
                    ServiceWorkerAlgorithm::MatchServiceWorkerRegistration {
                        storage_key, ..
                    } => storage_key,
                };
                claims.push(Claim::ExactOrigin(storage_key.clone()));
                match algorithm {
                    ServiceWorkerAlgorithm::StartRegister(job) |
                    ServiceWorkerAlgorithm::Unregister(job) => {
                        claims.push(Claim::Fact(job.scope_url.origin() == job.storage_key));
                        claims.push(Claim::Fact(job.script_url.origin() == job.storage_key));
                        claims.push(Claim::Url(registered_domain_name(&job.referrer)));
                        if let Some(things) = &job.scope_things {
                            claims.push(Claim::Fact(things.script_url.origin() == job.storage_key));
                            claims.push(Claim::Pipeline(things.worker_load_origin.pipeline_id));
                            claims.push(Claim::Fact(things.init.origin == job.storage_key));
                            if let Some(url) = &things.worker_load_origin.referrer_url {
                                claims.push(Claim::Url(registered_domain_name(url)));
                            }
                        }
                    },
                    ServiceWorkerAlgorithm::MatchServiceWorkerRegistration {
                        storage_key,
                        client_url,
                        ..
                    } => claims.push(Claim::Fact(client_url.origin() == *storage_key)),
                }
            },

            Message::CompleteMessagePortTransfer(router, ports) => {
                claims.push(self.owns_port_router(*router));
                claims.push(self.may_use_ports(sender, ports));
            },
            Message::MessagePortTransferResult(router, succeeded, failed) => {
                if let Some(router) = router {
                    claims.push(self.owns_port_router(*router));
                }
                claims.push(self.held_ports(sender, succeeded));
                claims.push(self.held_ports(sender, failed.keys()));
                claims.push(self.may_use_ports(sender, &shipped_ports(message)));
            },
            Message::NewMessagePort(router, port) => {
                claims.push(self.owns_port_router(*router));
                claims.push(Claim::New(port.namespace_id));
            },
            Message::NewMessagePortRouter(router, _) => {
                claims.push(Claim::New(router.namespace_id));
            },
            Message::RemoveMessagePortRouter(router) => {
                claims.push(self.owns_port_router(*router));
            },
            Message::RerouteMessagePort(port, task) => {
                claims.push(self.may_use_ports(sender, &ports_in(&task.data)));
                claims.push(match self.port_sender(sender, *port) {
                    PortSender::Nobody => Claim::Fact(false),
                    PortSender::Itself => origin_claim(&task.origin),
                    PortSender::Forwards => Claim::Fact(true),
                });
            },
            Message::MessagePortShipped(port) => {
                claims.push(self.may_use_ports(sender, [port]));
            },
            Message::EntanglePorts(port, other) => {
                claims.push(self.may_use_ports(sender, [port, other]));
            },
            Message::DisentanglePorts(port, other) => {
                claims.push(self.may_use_ports(sender, [port]));
                if let Some(other) = other {
                    let role = self.port_sender(sender, *other);
                    claims.push(Claim::Fact(role != PortSender::Nobody));
                }
            },

            Message::NewBroadcastChannelRouter(router, _, origin) => {
                claims.push(Claim::New(router.namespace_id));
                claims.push(Claim::ExactOrigin(origin.clone()));
            },
            Message::RemoveBroadcastChannelRouter(router, origin) |
            Message::NewBroadcastChannelNameInRouter(router, _, origin) |
            Message::RemoveBroadcastChannelNameInRouter(router, _, origin) => {
                claims.push(self.owns_broadcast_router(*router));
                claims.push(Claim::ExactOrigin(origin.clone()));
            },
            Message::ScheduleBroadcast(router, message) => {
                claims.push(self.owns_broadcast_router(*router));
                claims.push(Claim::ExactOrigin(message.origin.clone()));
                // Nothing can be transferred to several receivers.
                claims.push(Claim::Fact(ports_in(&message.data).is_empty()));
            },

            Message::RegisterWorkerAnimationFrameProvider(worker, _) |
            Message::UnregisterWorkerAnimationFrameProvider(worker) |
            Message::ChangeWorkerAnimationFrameProviderState(worker, _) => {
                claims.push(self.owns_animating_worker(*worker));
            },

            Message::FocusAncestorBrowsingContextsForFocusingSteps(child, _) => {
                if let Some(child) = child {
                    claims.push(self.owns_child(*child));
                }
            },
            Message::FocusRemoteBrowsingContext(target, _) |
            Message::GetTopForBrowsingContext(target, _) |
            Message::GetChildBrowsingContextCount(target, _) |
            Message::GetChildBrowsingContextId(target, _, _) => {
                claims.push(self.reach_browsing_context(*target));
            },
            Message::GetBrowsingContextInfo(target, _) |
            Message::GetDocumentOrigin(target, _) |
            Message::IsCurrentlyFullyActive(target, _) |
            Message::GetDocumentOriginDetails(target, _) => {
                claims.push(self.reach_pipeline(*target));
            },

            Message::LoadUrl(load_data, _, _) => self.load_data_claims(
                source,
                Some(source),
                LoadTarget::Itself,
                load_data,
                &mut claims,
            ),
            Message::ScriptLoadedURLInIFrame(load_info) => {
                self.iframe_claims(load_info, &mut claims);
            },
            Message::ScriptNewIFrame(load_info) => {
                self.iframe_claims(load_info, &mut claims);
                claims.push(Claim::Fact(
                    !self
                        .browsing_contexts
                        .contains_key(&load_info.info.browsing_context_id),
                ));
            },
            Message::CreateAuxiliaryWebView(request) => {
                claims.push(Claim::Pipeline(request.opener_pipeline_id));
                self.load_data_claims(
                    request.opener_pipeline_id,
                    None,
                    LoadTarget::Child,
                    &request.load_data,
                    &mut claims,
                );
            },
            Message::RemoveIFrame(child, _) => claims.push(self.owns_child(*child)),
            Message::IFrameSizes(sizes) => {
                claims.extend(
                    sizes
                        .iter()
                        .map(|size| self.owns_child(size.browsing_context_id)),
                );
            },
            Message::DiscardTopLevelBrowsingContext => {
                claims.push(Claim::Fact(browsing_context_id == webview_id));
            },
            Message::TraverseHistory(request) => {
                claims.push(Claim::Fact(request.webview_id == webview_id));
                claims.push(Claim::Fact(matches!(
                    request.source,
                    HistoryTraversalSource::Script
                )));
            },

            Message::PostMessage {
                target,
                source,
                source_origin,
                data,
                target_origin: _,
            } => {
                claims.push(Claim::Pipeline(*source));
                claims.push(origin_claim(source_origin));
                claims.push(self.reach_browsing_context(*target));
                claims.push(self.may_use_ports(sender, &ports_in(data)));
            },
            Message::ForwardDOMMessage(message, scope_url) => {
                claims.push(Claim::Pipeline(message.pipeline_id));
                claims.push(origin_claim(&message.origin));
                claims.push(Claim::Fact(scope_url.origin() == message.origin));
                claims.push(self.may_use_ports(sender, &ports_in(&message.data)));
            },
            Message::ForwardKeyboardScroll(target, _) => {
                let parent = self
                    .browsing_contexts
                    .get(&browsing_context_id)
                    .and_then(|context| context.parent_pipeline_id);
                claims.push(Claim::Fact(parent == Some(*target)));
            },

            Message::FinishJavaScriptEvaluation(id, _) => {
                claims.push(match self.script_messages.evaluations.get(id) {
                    Some(owner) => Claim::Owned(Some(*owner)),
                    None => Claim::Fact(false),
                });
            },
            // Same condition as `ServoInternals::is_servo_internal`.
            Message::ReportMemory(..) | Message::TriggerGarbageCollection => {
                claims.push(Claim::Fact(
                    pref!(expose_servointernals_globally) ||
                        self.pipelines.get(&source).is_some_and(|pipeline| {
                            (pipeline.url.scheme() == "about" && pipeline.url.path() == "memory") ||
                                self.privileged_urls.contains(&pipeline.url)
                        }),
                ));
            },
        }
        claims
    }

    /// Whether to act on a message that says it comes from `source`. If so, returns the webview
    /// of the source; the one in the message itself is not used.
    pub(super) fn admit_script_message(
        &mut self,
        sender: ScriptEventLoopId,
        (claimed_webview_id, source, message): &(
            WebViewId,
            PipelineId,
            ScriptToConstellationMessage,
        ),
    ) -> Option<WebViewId> {
        let class = message_class(message);
        let context = match self.script_messages.senders.source(sender, *source, class) {
            Some(context) => context,
            None if matches!(class, MessageClass::Sourceless) => (
                *claimed_webview_id,
                BrowsingContextId::from(*claimed_webview_id),
            ),
            None => return None,
        };
        let facts = match self.script_messages.worker_origins.get(&sender) {
            Some(origin) => SourceFacts {
                granted: origin_registered_domain_name(origin),
                origin: Some(origin.clone()),
                top: None,
                url: None,
                group: None,
            },
            None => {
                let partition = self.pipeline_partition(*source);
                let (granted, top) = partition
                    .map(|partition| (partition.site, partition.top_site))
                    .unwrap_or_default();
                SourceFacts {
                    granted,
                    origin: self.pipeline_origin(*source),
                    top,
                    url: self
                        .pipelines
                        .get(source)
                        .and_then(|pipeline| registered_domain_name(&pipeline.url)),
                    group: self.group_of(context.0),
                }
            },
        };
        let claims = self.script_message_claims(sender, *source, context, message);
        if !self
            .script_messages
            .senders
            .admits(sender, *source, class, &facts, &claims)
        {
            return None;
        }
        self.note_admitted_script_message(sender, message);
        Some(context.0)
    }

    fn note_admitted_script_message(
        &mut self,
        sender: ScriptEventLoopId,
        message: &ScriptToConstellationMessage,
    ) {
        use ScriptToConstellationMessage as Message;
        let state = &mut self.script_messages;
        for port in shipped_ports(message) {
            state.ports.post(sender, port);
        }
        match message {
            Message::NewMessagePort(_, port) => state.ports.create(sender, *port),
            Message::NewMessagePortRouter(router, _) => {
                state.port_routers.insert(*router, sender);
            },
            Message::RemoveMessagePortRouter(router) => {
                state.port_routers.remove(router);
            },
            Message::NewBroadcastChannelRouter(router, ..) => {
                state.broadcast_routers.insert(*router, sender);
            },
            Message::RemoveBroadcastChannelRouter(router, _) => {
                state.broadcast_routers.remove(router);
            },
            Message::MessagePortShipped(port) => {
                if let Some(clients) = state.service_worker_clients.get(&sender) {
                    for client in clients {
                        state.ports.post(sender, *port);
                        state.ports.deliver(*client, *port, true);
                    }
                }
            },
            Message::FinishJavaScriptEvaluation(id, _) => {
                state.evaluations.remove(id);
            },
            _ => {},
        }
    }
}

fn origin_claim(origin: &ImmutableOrigin) -> ScriptClaim {
    Claim::Origin(origin_registered_domain_name(origin))
}

/// Dedicated workers and worklets use the sender of their document's event loop, so
/// [`MessageClass::Documents`] includes them. Shared and service workers may only send
/// [`MessageClass::AnySender`] messages.
fn message_class(message: &ScriptToConstellationMessage) -> MessageClass {
    use ScriptToConstellationMessage as Message;
    match message {
        Message::LogEntry(..) | Message::RequestPipelineNamespace(..) => MessageClass::Sourceless,
        Message::CompleteMessagePortTransfer(..) |
        Message::MessagePortTransferResult(..) |
        Message::NewMessagePort(..) |
        Message::NewMessagePortRouter(..) |
        Message::RemoveMessagePortRouter(..) |
        Message::RerouteMessagePort(..) |
        Message::MessagePortShipped(..) |
        Message::EntanglePorts(..) |
        Message::DisentanglePorts(..) |
        Message::NewBroadcastChannelRouter(..) |
        Message::RemoveBroadcastChannelRouter(..) |
        Message::NewBroadcastChannelNameInRouter(..) |
        Message::RemoveBroadcastChannelNameInRouter(..) |
        Message::ScheduleBroadcast(..) |
        Message::CreateCanvasPaintThread(..) => MessageClass::AnySender,
        #[cfg(feature = "webgpu")]
        Message::RequestAdapter(..) | Message::GetWebGPUChan(..) => MessageClass::AnySender,
        _ => MessageClass::Documents,
    }
}

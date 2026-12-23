/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! This module contains the `EventLoop` type, which is the constellation's
//! view of a script thread. When an `EventLoop` is dropped, an `ExitScriptThread`
//! message is sent to the script thread, asking it to shut down.

use std::cell::RefCell;
use std::marker::PhantomData;
use std::rc::Rc;

use background_hang_monitor_api::{BackgroundHangMonitorControlMsg, HangAlert};
use embedder_traits::ScriptToEmbedderChan;
#[cfg(feature = "multiprocess")]
use embedder_traits::resources::ResourceBytes;
use isolation_core::LoopBinding;
use layout_api::ScriptThreadFactory;
use log::error;
use media::WindowGLContext;
use script_traits::{InitialScriptState, ScriptThreadMessage};
use serde::{Deserialize, Serialize};
use servo_base::generic_channel::{GenericReceiver, GenericSender, SendError};
use servo_base::id::ScriptEventLoopId;
#[cfg(feature = "multiprocess")]
use servo_config::opts::{self, Opts};
#[cfg(feature = "multiprocess")]
use servo_config::prefs::{self, Preferences};
use servo_constellation_traits::ServiceWorkerManagerFactory;
use servo_url::Host;
use storage_traits::StorageScope;

use crate::Constellation;

/// <https://html.spec.whatwg.org/multipage/#event-loop>
pub struct EventLoop {
    script_chan: GenericSender<ScriptThreadMessage>,
    id: ScriptEventLoopId,
    is_private: bool,
    /// Which partition's channels this loop may be handed (verified in `isolation_core`).
    binding: RefCell<LoopBinding<Host>>,
    /// When running in another process, this is an `IpcSender` to the BackgroundHangMonitor
    /// on the other side of the process boundary. When running in the same process, the
    /// BackgroundHangMonitor is shared among all [`EventLoop`]s so this will be `None`.
    background_hang_monitor_sender: Option<GenericSender<BackgroundHangMonitorControlMsg>>,
    dont_send_or_sync: PhantomData<Rc<()>>,
}

impl Drop for EventLoop {
    fn drop(&mut self) {
        self.send_message_to_background_hang_monitor(&BackgroundHangMonitorControlMsg::Exit);

        if let Err(error) = self.script_chan.send(ScriptThreadMessage::ExitScriptThread) {
            error!("Did not successfully request EventLoop exit: {error}");
        }
    }
}

impl EventLoop {
    pub(crate) fn spawn<STF: ScriptThreadFactory, SWF: ServiceWorkerManagerFactory>(
        constellation: &mut Constellation<STF, SWF>,
        is_private: bool,
    ) -> Result<Rc<Self>, SendError> {
        let (script_chan, script_port) =
            servo_base::generic_channel::channel().expect("Pipeline script chan");

        let embedder_chan = constellation.embedder_proxy.sender.clone();
        let eventloop_waker = constellation.embedder_proxy.event_loop_waker.clone();
        let script_to_embedder_sender = ScriptToEmbedderChan::new(embedder_chan, eventloop_waker);

        let event_loop_id = ScriptEventLoopId::new();
        // Everything that is sent to threads that serve all sites goes through this.
        let scope = constellation.add_script_scope(event_loop_id);
        let pipeline_namespace_id = constellation.next_pipeline_namespace_id();
        let script_to_constellation_sender =
            constellation.add_script_event_loop(event_loop_id, pipeline_namespace_id)?;
        let resource_threads = if is_private {
            &constellation.private_resource_threads
        } else {
            &constellation.public_resource_threads
        }
        .scoped_to(event_loop_id);
        let storage_threads = if is_private {
            &constellation.private_storage_threads
        } else {
            &constellation.public_storage_threads
        }
        // Nothing that belongs to no pipeline has storage.
        .scoped_to(StorageScope {
            event_loop: event_loop_id,
            top_site: None,
            site: None,
        });

        let initial_script_state = InitialScriptState {
            id: event_loop_id,
            script_to_constellation_sender,
            script_to_embedder_sender: scope.embedder(&script_to_embedder_sender),
            namespace_request_sender: constellation.namespace_ipc_sender.clone(),
            #[cfg(feature = "devtools")]
            devtools_server_sender: constellation
                .script_to_devtools_callback()
                .and_then(|callback| scope.devtools(&callback)),
            #[cfg(feature = "bluetooth")]
            bluetooth_sender: scope.bluetooth(&constellation.bluetooth_ipc_sender),
            system_font_service: scope.fonts(constellation.system_font_service.to_sender()),
            resource_threads,
            storage_threads,
            time_profiler_sender: scope.time_profiler(&constellation.time_profiler_chan),
            memory_profiler_sender: constellation.mem_profiler_chan.scoped_to(event_loop_id),
            constellation_to_script_sender: script_chan,
            constellation_to_script_receiver: script_port,
            pipeline_namespace_id,
            cross_process_paint_api: scope
                .paint(&constellation.paint_proxy.cross_process_paint_api),
            #[cfg(feature = "webgl")]
            webgl_chan: constellation
                .webgl_threads
                .as_ref()
                .map(|threads| scope.webgl(&threads.pipeline())),
            webxr_registry: constellation.webxr_registry.clone(),
            player_context: WindowGLContext::get(),
            privileged_urls: constellation.privileged_urls.clone(),
            user_contents_for_manager_id: constellation.user_contents_for_manager_id.clone(),
            online: constellation.online(),
        };

        #[cfg(feature = "multiprocess")]
        let event_loop = if opts::get().multiprocess {
            Self::spawn_in_process(constellation, initial_script_state, is_private)?
        } else {
            Self::spawn_in_thread(constellation, initial_script_state, is_private)
        };
        #[cfg(not(feature = "multiprocess"))]
        let event_loop = Self::spawn_in_thread(constellation, initial_script_state, is_private);

        let event_loop = Rc::new(event_loop);
        constellation.add_event_loop(&event_loop);
        Ok(event_loop)
    }

    fn spawn_in_thread<STF: ScriptThreadFactory, SWF: ServiceWorkerManagerFactory>(
        constellation: &mut Constellation<STF, SWF>,
        initial_script_state: InitialScriptState,
        is_private: bool,
    ) -> Self {
        let script_chan = initial_script_state.constellation_to_script_sender.clone();
        let id = initial_script_state.id;
        let background_hang_monitor_register = constellation
            .background_monitor_register
            .clone()
            .expect("Couldn't start content, no background monitor has been initiated");
        let join_handle = STF::create(
            initial_script_state,
            constellation.layout_factory.clone(),
            constellation.image_cache_factory.clone(),
            background_hang_monitor_register,
        );
        constellation.add_event_loop_join_handle(join_handle);

        Self {
            script_chan,
            id,
            is_private,
            binding: RefCell::new(LoopBinding::new(
                constellation.split_event_loops,
                is_private,
            )),
            background_hang_monitor_sender: None,
            dont_send_or_sync: PhantomData,
        }
    }

    #[cfg(feature = "multiprocess")]
    fn spawn_in_process<STF: ScriptThreadFactory, SWF: ServiceWorkerManagerFactory>(
        constellation: &mut Constellation<STF, SWF>,
        initial_script_state: InitialScriptState,
        is_private: bool,
    ) -> Result<Self, SendError> {
        let script_chan = initial_script_state.constellation_to_script_sender.clone();
        let id = initial_script_state.id;

        let (background_hand_monitor_sender, backgrond_hand_monitor_receiver) =
            servo_base::generic_channel::channel().expect("Sampler chan");
        let (lifeline_sender, lifeline_receiver) =
            servo_base::generic_channel::channel().expect("Failed to create lifeline channel");

        let process = crate::sandboxing::spawn_multiprocess(
            crate::UnprivilegedContent::ScriptEventLoop(NewScriptEventLoopProcessInfo {
                initial_script_state,
                constellation_to_bhm_receiver: backgrond_hand_monitor_receiver,
                bhm_to_constellation_sender: constellation.background_hang_monitor_sender.clone(),
                lifeline_sender,
                opts: (*opts::get()).clone(),
                prefs: Box::new(prefs::get().clone()),
                broken_image_icon_data: constellation.broken_image_icon_data.clone(),
            }),
        )?;

        let crossbeam_receiver = lifeline_receiver.route_preserving_errors();
        constellation
            .process_manager
            .add(crossbeam_receiver, process);

        Ok(Self {
            script_chan,
            id,
            is_private,
            binding: RefCell::new(LoopBinding::new(
                constellation.split_event_loops,
                is_private,
            )),
            background_hang_monitor_sender: Some(background_hand_monitor_sender),
            dont_send_or_sync: PhantomData,
        })
    }

    pub(crate) fn id(&self) -> ScriptEventLoopId {
        self.id
    }

    pub(crate) fn is_private(&self) -> bool {
        self.is_private
    }

    /// Whether this loop may host a document of `site` under `top_site`.
    pub(crate) fn admits(
        &self,
        is_private: bool,
        top_site: &Option<Host>,
        site: &Option<Host>,
    ) -> bool {
        self.binding.borrow().admits(is_private, top_site, site)
    }

    /// Record that this loop is about to receive the channels of a pipeline of `site` under
    /// `top_site`. They must not be sent if this returns false.
    #[must_use]
    pub(crate) fn bind(
        &self,
        is_private: bool,
        top_site: Option<Host>,
        site: Option<Host>,
    ) -> bool {
        self.binding.borrow_mut().bind(is_private, top_site, site)
    }

    /// Send a message to the event loop.
    pub fn send(&self, msg: ScriptThreadMessage) -> Result<(), SendError> {
        self.script_chan.send(msg)
    }

    /// If this is [`EventLoop`] is in another process, send a message to its `BackgroundHangMonitor`,
    /// otherwise do nothing.
    pub(crate) fn send_message_to_background_hang_monitor(
        &self,
        message: &BackgroundHangMonitorControlMsg,
    ) {
        if let Some(background_hang_monitor_sender) = &self.background_hang_monitor_sender &&
            let Err(error) = background_hang_monitor_sender.send(message.clone())
        {
            error!("Could not send message ({message:?}) to BHM: {error}");
        }
    }
}

/// All of the information necessary to create a new script [`EventLoop`] in a new process.
#[derive(Deserialize, Serialize)]
#[cfg(feature = "multiprocess")]
pub struct NewScriptEventLoopProcessInfo {
    pub initial_script_state: InitialScriptState,
    pub constellation_to_bhm_receiver: GenericReceiver<BackgroundHangMonitorControlMsg>,
    pub bhm_to_constellation_sender: GenericSender<HangAlert>,
    pub lifeline_sender: GenericSender<()>,
    pub opts: Opts,
    pub prefs: Box<Preferences>,
    /// The broken image icon data that is used to create an image to show in place of broken images.
    pub broken_image_icon_data: ResourceBytes,
}

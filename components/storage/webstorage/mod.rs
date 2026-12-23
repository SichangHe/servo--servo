/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

mod engines;

use std::borrow::ToOwned;
use std::collections::BTreeMap;
use std::collections::hash_map::Entry;
use std::path::PathBuf;
use std::sync::Arc;
use std::thread;

use isolation_core::{StorageGrants, StorageRequest};
use log::warn;
use malloc_size_of::MallocSizeOf;
use malloc_size_of_derive::MallocSizeOf;
use net_traits::pub_domains::{origin_registered_domain_name, registered_domain_name};
use profile_traits::mem::{
    ProcessReports, ProfilerChan as MemProfilerChan, Report, ReportKind, perform_memory_report,
};
use profile_traits::path;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use servo_base::generic_channel::{self, GenericReceiver, GenericSender};
use servo_base::id::{ScriptEventLoopId, WebViewId};
use servo_base::threadpool::ThreadPool;
use servo_base::{read_json_from_file, write_json_to_file};
use servo_url::{Host, ImmutableOrigin, ServoUrl};
use storage_traits::webstorage_thread::{OriginDescriptor, WebStorageThreadMsg, WebStorageType};
use uuid::Uuid;

use crate::webstorage::engines::WebStorageEngine;
use crate::webstorage::engines::sqlite::SqliteEngine;

const QUOTA_SIZE_LIMIT: usize = 5 * 1024 * 1024;

pub trait WebStorageThreadFactory {
    fn new(
        storage_directory: Option<PathBuf>,
        mem_profiler_chan: MemProfilerChan,
        reporter_name: String,
    ) -> Self;
}

impl WebStorageThreadFactory for GenericSender<WebStorageThreadMsg> {
    fn new(
        storage_directory: Option<PathBuf>,
        mem_profiler_chan: MemProfilerChan,
        reporter_name: String,
    ) -> GenericSender<WebStorageThreadMsg> {
        let (chan, port) = generic_channel::channel().unwrap();
        let chan2 = chan.clone();
        thread::Builder::new()
            .name("WebStorageManager".to_owned())
            .spawn(move || {
                mem_profiler_chan.run_with_memory_reporting(
                    || WebStorageManager::new(port, storage_directory).start(),
                    reporter_name,
                    chan2,
                    WebStorageThreadMsg::CollectMemoryReport,
                );
            })
            .expect("Thread spawning failed");
        chan
    }
}

#[derive(Default, Deserialize, MallocSizeOf, Serialize)]
pub struct StorageOrigins {
    // TODO: Consider grouping by eTLD+1
    // TODO: Consider ImmutableOrigin instead of String for tracking origins
    origin_descriptors: FxHashMap<String, OriginDescriptor>,
}

impl StorageOrigins {
    fn new() -> Self {
        StorageOrigins {
            origin_descriptors: FxHashMap::default(),
        }
    }

    /// Ensures that an origin descriptor exists for the given origin.
    ///
    /// Returns `true` if a new origin descriptor was created, or `false` if
    /// one already existed.
    fn ensure_origin_descriptor(&mut self, origin: &ImmutableOrigin) -> bool {
        let origin = origin.ascii_serialization().into_owned();
        match self.origin_descriptors.entry(origin.clone()) {
            Entry::Occupied(_) => false,
            Entry::Vacant(entry) => {
                entry.insert(OriginDescriptor::new(origin));
                true
            },
        }
    }

    fn origin_descriptors(&self) -> Vec<OriginDescriptor> {
        self.origin_descriptors.values().cloned().collect()
    }

    fn take_origins_for_sites(&mut self, sites: &[String]) -> Vec<ImmutableOrigin> {
        // TODO: This can use `extract_if` once MSVR is bumbed (>=1.88)

        let mut result = Vec::new();

        self.origin_descriptors.retain(|_, descriptor| {
            let url =
                ServoUrl::parse(&descriptor.name).expect("Should always be able to parse origins.");

            let Some(domain) = registered_domain_name(&url) else {
                warn!("Failed to get a registered domain name for: {url}");
                return true;
            };
            let domain = domain.to_string();

            if sites.contains(&domain) {
                result.push(url.origin());
                false
            } else {
                true
            }
        });

        result
    }
}

/// What web storage data is keyed by: the origin, and for a third-party context the
/// top-level site it is embedded under (`None` when the top-level site is the origin's own
/// site, which is also the key of all data stored before top-level partitioning).
/// `top` comes from the scope's grant (`isolation_core::StorageGrants::partition_top`).
#[derive(Clone, Debug, Eq, Hash, MallocSizeOf, PartialEq)]
pub struct StorageKey {
    top: Option<String>,
    origin: ImmutableOrigin,
}

impl StorageKey {
    fn first_party(origin: ImmutableOrigin) -> Self {
        StorageKey { top: None, origin }
    }

    /// Cleared by `ClearDataForSites(sites)`: data of those origins (in any top-level
    /// context), and data stored by anyone under one of those sites as top-level site.
    fn matches_sites(&self, origins: &[ImmutableOrigin], sites: &[String]) -> bool {
        origins.contains(&self.origin) || self.top.as_ref().is_some_and(|top| sites.contains(top))
    }
}

#[derive(Clone, Default, MallocSizeOf)]
pub struct OriginEntry {
    tree: BTreeMap<String, String>,
    size: usize,
}

impl OriginEntry {
    pub fn inner(&self) -> &BTreeMap<String, String> {
        &self.tree
    }

    pub fn insert(&mut self, key: String, value: String) -> Option<String> {
        let key_len = key.len();
        let value_len = value.len();
        let old_value = self.tree.insert(key, value);
        let size_change = match &old_value {
            Some(old) => value_len as isize - old.len() as isize,
            None => (key_len + value_len) as isize,
        };
        self.size = (self.size as isize + size_change) as usize;
        old_value
    }

    pub fn remove(&mut self, key: &str) -> Option<String> {
        let old_value = self.tree.remove(key);
        if let Some(old) = &old_value {
            self.size -= key.len() + old.len();
        }
        old_value
    }

    pub fn clear(&mut self) {
        self.tree.clear();
        self.size = 0;
    }

    pub fn size(&self) -> usize {
        self.size
    }
}

struct WebStorageEnvironment<E: WebStorageEngine> {
    engine: E,
    data: OriginEntry,
}

impl<E: WebStorageEngine> MallocSizeOf for WebStorageEnvironment<E> {
    fn size_of(&self, ops: &mut malloc_size_of::MallocSizeOfOps) -> usize {
        self.data.size_of(ops)
    }
}

impl<E: WebStorageEngine> WebStorageEnvironment<E> {
    fn new(engine: E) -> Self {
        WebStorageEnvironment {
            data: engine.load().unwrap_or_default(),
            engine,
        }
    }

    fn clear(&mut self) {
        self.data.clear();
        let _ = self.engine.clear();
    }

    fn delete(&mut self, key: &str) {
        let _ = self.engine.delete(key);
    }

    fn set(&mut self, key: &str, value: &str) {
        let _ = self.engine.set(key, value);
    }
}

impl<E: WebStorageEngine> Drop for WebStorageEnvironment<E> {
    fn drop(&mut self) {
        self.engine.save(&self.data);
    }
}

struct WebStorageManager {
    port: GenericReceiver<WebStorageThreadMsg>,
    session_storage_origins: StorageOrigins,
    local_storage_origins: StorageOrigins,
    session_data: FxHashMap<WebViewId, FxHashMap<StorageKey, OriginEntry>>,
    storage_directory: Option<PathBuf>,
    thread_pool: Arc<ThreadPool>,
    environments: FxHashMap<StorageKey, WebStorageEnvironment<SqliteEngine>>,
    /// What each script event loop may access, as granted by the constellation
    /// (verified in `isolation_core`).
    grants: StorageGrants<ScriptEventLoopId, WebViewId, Host>,
}

impl WebStorageManager {
    fn new(
        port: GenericReceiver<WebStorageThreadMsg>,
        storage_directory: Option<PathBuf>,
    ) -> WebStorageManager {
        let local_storage_origins = storage_directory
            .as_ref()
            .and_then(|storage_directory| {
                read_json_from_file(storage_directory, "localstorage.json").ok()
            })
            .unwrap_or_default();

        WebStorageManager {
            port,
            session_storage_origins: StorageOrigins::new(),
            local_storage_origins,
            session_data: FxHashMap::default(),
            storage_directory,
            thread_pool: ThreadPool::global(),
            environments: FxHashMap::default(),
            grants: StorageGrants::new(),
        }
    }
}

impl WebStorageManager {
    fn start(&mut self) {
        while let Ok(msg) = self.port.recv() {
            let msg = match msg {
                WebStorageThreadMsg::Grant {
                    event_loop,
                    webview,
                    top_site,
                    site,
                } => {
                    self.grants.grant(event_loop, webview, top_site, site);
                    continue;
                },
                WebStorageThreadMsg::ScopeClosed(event_loop) => {
                    self.grants.forget(event_loop);
                    continue;
                },
                WebStorageThreadMsg::FromScript(event_loop, msg) => {
                    if !self.script_may_send(event_loop, &msg) {
                        warn!("Dropping web storage request outside {event_loop:?}'s partition");
                        continue;
                    }
                    // Top-level part of the key: from the grant, never from the message.
                    let top = match *msg {
                        WebStorageThreadMsg::Clone { .. } => None,
                        _ => self
                            .grants
                            .partition_top(event_loop)
                            .map(|top| top.to_string()),
                    };
                    (*msg, top)
                },
                msg => (msg, None),
            };
            let (msg, top) = msg;
            if !self.handle(msg, top) {
                break;
            }
        }
    }

    /// Whether a script event loop may send `msg`: only data requests within its grant.
    /// The decision is `isolation_core::StorageGrants::script_may_send`; this only reduces the
    /// message to what it needs (the claimed origin's registered domain, the webviews).
    fn script_may_send(&self, event_loop: ScriptEventLoopId, msg: &WebStorageThreadMsg) -> bool {
        let request = match msg {
            WebStorageThreadMsg::Length(_, _, webview, origin) |
            WebStorageThreadMsg::Key(_, _, webview, origin, _) |
            WebStorageThreadMsg::Keys(_, _, webview, origin) |
            WebStorageThreadMsg::GetItem(_, _, webview, origin, _) |
            WebStorageThreadMsg::SetItem(_, _, webview, origin, _, _) |
            WebStorageThreadMsg::RemoveItem(_, _, webview, origin, _) |
            WebStorageThreadMsg::Clear(_, _, webview, origin) => StorageRequest::Data {
                webview: *webview,
                claimed_site: origin_registered_domain_name(origin),
            },
            WebStorageThreadMsg::Clone { src, dest, .. } => StorageRequest::Clone {
                src: *src,
                dest: *dest,
                dest_has_session_data: self.session_data.contains_key(dest),
            },
            WebStorageThreadMsg::ListOrigins(..) |
            WebStorageThreadMsg::ClearDataForSites(..) |
            WebStorageThreadMsg::Exit(..) |
            WebStorageThreadMsg::CollectMemoryReport(..) |
            WebStorageThreadMsg::Grant { .. } |
            WebStorageThreadMsg::ScopeClosed(..) |
            WebStorageThreadMsg::FromScript(..) => StorageRequest::Other,
        };
        self.grants.script_may_send(event_loop, &request)
    }

    /// Serve one trusted (or checked) message for the top-level key part `top`; returns
    /// `false` on `Exit`.
    fn handle(&mut self, msg: WebStorageThreadMsg, top: Option<String>) -> bool {
        let key = |origin: ImmutableOrigin| StorageKey {
            top: top.clone(),
            origin,
        };
        match msg {
            WebStorageThreadMsg::Length(sender, storage_type, webview_id, url) => {
                self.length(sender, storage_type, webview_id, key(url))
            },
            WebStorageThreadMsg::Key(sender, storage_type, webview_id, url, index) => {
                self.key(sender, storage_type, webview_id, key(url), index)
            },
            WebStorageThreadMsg::Keys(sender, storage_type, webview_id, url) => {
                self.keys(sender, storage_type, webview_id, key(url))
            },
            WebStorageThreadMsg::SetItem(sender, storage_type, webview_id, url, name, value) => {
                self.set_item(sender, storage_type, webview_id, key(url), name, value);
            },
            WebStorageThreadMsg::GetItem(sender, storage_type, webview_id, url, name) => {
                self.request_item(sender, storage_type, webview_id, key(url), name)
            },
            WebStorageThreadMsg::RemoveItem(sender, storage_type, webview_id, url, name) => {
                self.remove_item(sender, storage_type, webview_id, key(url), name);
            },
            WebStorageThreadMsg::Clear(sender, storage_type, webview_id, url) => {
                self.clear(sender, storage_type, webview_id, key(url));
            },
            WebStorageThreadMsg::Clone {
                sender,
                src: src_webview_id,
                dest: dest_webview_id,
            } => {
                self.clone(src_webview_id, dest_webview_id);
                let _ = sender.send(());
            },
            WebStorageThreadMsg::ListOrigins(sender, storage_type) => {
                let _ = sender.send(self.origin_descriptors(storage_type));
            },
            WebStorageThreadMsg::ClearDataForSites(sender, storage_type, sites) => {
                self.clear_data_for_sites(storage_type, &sites);
                let _ = sender.send(());
            },
            WebStorageThreadMsg::CollectMemoryReport(sender) => {
                let reports = self.collect_memory_reports();
                sender.send(ProcessReports::new(reports));
            },
            WebStorageThreadMsg::Exit(sender) => {
                // Nothing to do since we save localstorage set eagerly.
                let _ = sender.send(());
                return false;
            },
            WebStorageThreadMsg::Grant { .. } |
            WebStorageThreadMsg::ScopeClosed(..) |
            WebStorageThreadMsg::FromScript(..) => {
                warn!("Unexpected nested web storage grant or script message");
            },
        }
        true
    }

    fn collect_memory_reports(&self) -> Vec<Report> {
        let mut reports = vec![];
        perform_memory_report(|ops| {
            reports.push(Report {
                path: path!["storage", "local"],
                kind: ReportKind::ExplicitJemallocHeapSize,
                size: self.environments.size_of(ops) + self.local_storage_origins.size_of(ops),
            });

            reports.push(Report {
                path: path!["storage", "session"],
                kind: ReportKind::ExplicitJemallocHeapSize,
                size: self.session_data.size_of(ops) + self.session_storage_origins.size_of(ops),
            });
        });
        reports
    }

    fn save_local_storage_origins(&self) {
        if let Some(ref storage_directory) = self.storage_directory {
            write_json_to_file(
                &self.local_storage_origins,
                storage_directory,
                "localstorage.json",
            );
        }
    }

    fn get_origin_location(&self, key: &StorageKey) -> Option<PathBuf> {
        match &self.storage_directory {
            Some(storage_directory) => {
                const NAMESPACE_SERVO_WEBSTORAGE: &uuid::Uuid = &Uuid::from_bytes([
                    0x37, 0x9e, 0x56, 0xb0, 0x1a, 0x76, 0x44, 0xc5, 0xa4, 0xdb, 0xe2, 0x18, 0xc5,
                    0xc8, 0xa3, 0x5d,
                ]);
                let origin_uuid = Uuid::new_v5(
                    NAMESPACE_SERVO_WEBSTORAGE,
                    key.origin.ascii_serialization().as_bytes(),
                );
                let origin_dir = storage_directory
                    .join("webstorage")
                    .join(origin_uuid.to_string());
                // First-party data stays where it was; data of the origin as a third party
                // under top-level site `top` goes below it, so deleting the origin's
                // directory deletes its partitions too.
                Some(match &key.top {
                    None => origin_dir,
                    Some(top) => origin_dir
                        .join("partitions")
                        .join(Uuid::new_v5(NAMESPACE_SERVO_WEBSTORAGE, top.as_bytes()).to_string()),
                })
            },
            None => None,
        }
    }

    fn add_new_environment(&mut self, key: &StorageKey) -> Result<(), rusqlite::Error> {
        let origin_location = self.get_origin_location(key);

        let engine = SqliteEngine::new(&origin_location, self.thread_pool.clone())?;
        let environment = WebStorageEnvironment::new(engine);
        self.environments.insert(key.clone(), environment);
        Ok(())
    }

    fn get_environment(
        &mut self,
        key: &StorageKey,
    ) -> Result<&WebStorageEnvironment<SqliteEngine>, rusqlite::Error> {
        if self.environments.contains_key(key) {
            return Ok(self
                .environments
                .get(key)
                .expect("environment should exist after contains_key check"));
        }

        self.add_new_environment(key)?;

        Ok(self
            .environments
            .get(key)
            .expect("environment should exist after add_new_environment"))
    }

    fn get_environment_mut(
        &mut self,
        key: &StorageKey,
    ) -> Result<&mut WebStorageEnvironment<SqliteEngine>, rusqlite::Error> {
        if self.environments.contains_key(key) {
            return Ok(self
                .environments
                .get_mut(key)
                .expect("environment should exist after contains_key check"));
        }

        self.add_new_environment(key)?;

        Ok(self
            .environments
            .get_mut(key)
            .expect("environment should exist after add_new_environment"))
    }

    fn select_data(
        &mut self,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
    ) -> Option<&OriginEntry> {
        match storage_type {
            WebStorageType::Session => self
                .session_data
                .get(&webview_id)
                .and_then(|origin_map| origin_map.get(&key)),
            WebStorageType::Local => {
                // FIXME: Selecting data for read only operations should not
                // create a new origin descriptor. However, this currently
                // needs to happen because get_environment always creates an
                // environment, even for read only operations.
                if self
                    .local_storage_origins
                    .ensure_origin_descriptor(&key.origin)
                {
                    self.save_local_storage_origins();
                }
                match self.get_environment(&key) {
                    Ok(env) => Some(&env.data),
                    Err(e) => {
                        warn!("Failed to get storage environment: {:?}", e);
                        None
                    },
                }
            },
        }
    }

    fn select_data_mut(
        &mut self,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
    ) -> Option<&mut OriginEntry> {
        match storage_type {
            WebStorageType::Session => self
                .session_data
                .get_mut(&webview_id)
                .and_then(|origin_map| origin_map.get_mut(&key)),
            WebStorageType::Local => {
                // FIXME: Selecting data for read only operations should not
                // create a new origin descriptor. However, this currently
                // needs to happen because get_environment always creates an
                // environment, even for read only operations.
                if self
                    .local_storage_origins
                    .ensure_origin_descriptor(&key.origin)
                {
                    self.save_local_storage_origins();
                }
                match self.get_environment_mut(&key) {
                    Ok(env) => Some(&mut env.data),
                    Err(e) => {
                        warn!("Failed to get storage environment: {:?}", e);
                        None
                    },
                }
            },
        }
    }

    fn ensure_data_mut(
        &mut self,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
    ) -> Option<&mut OriginEntry> {
        match storage_type {
            WebStorageType::Session => {
                self.session_storage_origins
                    .ensure_origin_descriptor(&key.origin);
                Some(
                    self.session_data
                        .entry(webview_id)
                        .or_default()
                        .entry(key)
                        .or_default(),
                )
            },
            WebStorageType::Local => {
                if self
                    .local_storage_origins
                    .ensure_origin_descriptor(&key.origin)
                {
                    self.save_local_storage_origins();
                }
                match self.get_environment_mut(&key) {
                    Ok(env) => Some(&mut env.data),
                    Err(e) => {
                        warn!("Failed to get storage environment: {:?}", e);
                        None
                    },
                }
            },
        }
    }

    fn length(
        &mut self,
        sender: GenericSender<usize>,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
    ) {
        let data = self.select_data(storage_type, webview_id, key);
        sender
            .send(data.map_or(0, |entry| entry.inner().len()))
            .unwrap();
    }

    fn key(
        &mut self,
        sender: GenericSender<Option<String>>,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
        index: u32,
    ) {
        let data = self.select_data(storage_type, webview_id, key);
        let key = data
            .and_then(|entry| entry.inner().keys().nth(index as usize))
            .cloned();
        sender.send(key).unwrap();
    }

    fn keys(
        &mut self,
        sender: GenericSender<Vec<String>>,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
    ) {
        let data = self.select_data(storage_type, webview_id, key);
        let keys = data.map_or(vec![], |entry| entry.inner().keys().cloned().collect());

        sender.send(keys).unwrap();
    }

    /// Sends Ok(changed, Some(old_value)) in case there was a previous
    /// value with the same key name but with different value name
    /// otherwise sends Err(()) to indicate that the operation would result in
    /// exceeding the quota limit
    fn set_item(
        &mut self,
        sender: GenericSender<Result<(bool, Option<String>), ()>>,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
        name: String,
        value: String,
    ) {
        let Some(entry) = self.ensure_data_mut(storage_type, webview_id, key.clone()) else {
            sender.send(Err(())).unwrap();
            return;
        };
        let total_size = entry.size();

        let mut new_total_size = total_size + value.len();
        if let Some(old_value) = entry.inner().get(&name) {
            if old_value == &value {
                sender.send(Ok((false, None))).unwrap();
                return;
            }
            new_total_size -= old_value.len();
        } else {
            new_total_size += name.len();
        }

        let message = if new_total_size > QUOTA_SIZE_LIMIT {
            Err(())
        } else if storage_type == WebStorageType::Local {
            let old_value = entry.insert(name.clone(), value.clone());
            if let Ok(env) = self.get_environment_mut(&key) {
                env.set(&name, &value);
            }
            Ok((true, old_value))
        } else {
            Ok((true, entry.insert(name, value)))
        };
        sender.send(message).unwrap();
    }

    fn request_item(
        &mut self,
        sender: GenericSender<Option<String>>,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
        name: String,
    ) {
        let data = self.select_data(storage_type, webview_id, key);
        sender
            .send(data.and_then(|entry| entry.inner().get(&name)).cloned())
            .unwrap();
    }

    /// Sends Some(old_value) in case there was a previous value with the key name, otherwise sends None
    fn remove_item(
        &mut self,
        sender: GenericSender<Option<String>>,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
        name: String,
    ) {
        let data = self.select_data_mut(storage_type, webview_id, key.clone());
        let old_value = data.and_then(|entry| entry.remove(&name));
        sender.send(old_value).unwrap();
        if storage_type == WebStorageType::Local &&
            let Ok(env) = self.get_environment_mut(&key)
        {
            env.delete(&name);
        }
    }

    fn clear(
        &mut self,
        sender: GenericSender<bool>,
        storage_type: WebStorageType,
        webview_id: WebViewId,
        key: StorageKey,
    ) {
        let data = self.select_data_mut(storage_type, webview_id, key.clone());
        sender
            .send(data.is_some_and(|entry| {
                if !entry.inner().is_empty() {
                    entry.clear();
                    true
                } else {
                    false
                }
            }))
            .unwrap();
        if storage_type == WebStorageType::Local &&
            let Ok(env) = self.get_environment_mut(&key)
        {
            env.clear();
        }
    }

    fn clone(&mut self, src_webview_id: WebViewId, dest_webview_id: WebViewId) {
        let Some(src_origin_entries) = self.session_data.get(&src_webview_id) else {
            return;
        };

        let dest_origin_entries = src_origin_entries.clone();
        self.session_data
            .insert(dest_webview_id, dest_origin_entries);
    }

    fn origin_descriptors(&mut self, storage_type: WebStorageType) -> Vec<OriginDescriptor> {
        match storage_type {
            WebStorageType::Session => self.session_storage_origins.origin_descriptors(),
            WebStorageType::Local => self.local_storage_origins.origin_descriptors(),
        }
    }

    fn clear_data_for_sites(&mut self, storage_type: WebStorageType, sites: &[String]) {
        match storage_type {
            WebStorageType::Session => {
                let origins = self.session_storage_origins.take_origins_for_sites(sites);

                self.session_data.retain(|_, origins_map| {
                    origins_map.retain(|key, _| !key.matches_sites(&origins, sites));
                    !origins_map.is_empty()
                });
            },
            WebStorageType::Local => {
                let origins = self.local_storage_origins.take_origins_for_sites(sites);

                self.environments
                    .retain(|key, _| !key.matches_sites(&origins, sites));
                if self.storage_directory.is_some() {
                    for origin in origins {
                        let origin_location = self
                            .get_origin_location(&StorageKey::first_party(origin.clone()))
                            .expect("Should always be able to get origin location.");

                        if let Err(error) = std::fs::remove_dir_all(&origin_location) {
                            warn!("Failed to delete origin location: {:?}", error);
                            self.local_storage_origins.ensure_origin_descriptor(&origin);
                        }
                    }

                    self.save_local_storage_origins();
                }
            },
        }
    }
}

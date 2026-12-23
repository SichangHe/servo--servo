/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Network partitions: cookies, HTTP cache (memory and disk), auth cache, CORS cache, HSTS list,
//! connection pool and certificate overrides are kept per site.
//!
//! The partition of a request is derived here, from the grant the constellation sent for the
//! event loop whose channel the message arrived on ([`CoreResourceMsg::FromScript`]), never from
//! any field of the message. Messages from scripts that would reach across partitions
//! (listing or clearing everything, exiting, embedder operations, ...) are dropped.
//! Messages on the unscoped sender (constellation, embedder, tests) use the base state and the
//! clear/list operations among them also cover every partition.

use std::path::PathBuf;
use std::sync::Arc;

use isolation_core::{NetGrants, NetRequest, Route};
use net_traits::pub_domains::origin_registered_domain_name;
use net_traits::{CoreResourceMsg, SiteDescriptor};
use parking_lot::RwLock;
use rustc_hash::FxHashMap;
use servo_base::id::ScriptEventLoopId;
use servo_url::Host;

use crate::connector::{
    CACertificates, CertificateErrorOverrideManager, create_http_client, create_tls_config,
};
use crate::cookie_storage::CookieStorage;
use crate::embedder::NetToEmbedderMsg;
use crate::fetch::cors_cache::CorsCache;
use crate::http_cache::{HttpCache, HttpCacheAssignment};
use crate::http_loader::HttpState;
use crate::resource_thread::AuthCache;
use embedder_traits::GenericEmbedderProxy;

/// What isolates two sets of network state. The private flag is the [`PartitionGroup`] itself
/// (public and private each have their own group, fed by their own channel).
pub type PartitionKey = isolation_core::PartitionKey<Host, ScriptEventLoopId>;

/// File-name-safe injective encoding of a site key: `<frame>` for a first-party key
/// (top == frame, same name as before top-level partitioning), `<top>+<frame>` otherwise; each
/// part keeps alphanumerics, `-`, `.` and escapes everything else as `_XX` (so `+` only
/// separates). `None` for opaque keys, which are never persisted.
pub fn file_stem(key: &PartitionKey) -> Option<String> {
    let PartitionKey::Site(top, site) = key else {
        return None;
    };
    if top == site {
        return Some(site_stem(site));
    }
    Some(format!("{}+{}", site_stem(top), site_stem(site)))
}

fn site_stem(site: &Host) -> String {
    let site = site.to_string();
    let mut out = String::with_capacity(site.len());
    for byte in site.bytes() {
        if byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'.' {
            out.push(byte as char);
        } else {
            out.push_str(&format!("_{byte:02x}"));
        }
    }
    // `.` and `..` must not be path components.
    if out.is_empty() || out.starts_with('.') {
        out.insert(0, '_');
    }
    out
}

/// Reduce a script's message to what routing needs. The routing decision itself is
/// [`NetGrants::route`] in the verified `isolation_core`.
pub fn classify(msg: &CoreResourceMsg) -> NetRequest<Host> {
    use CoreResourceMsg::*;
    match msg {
        Fetch(..) |
        Cancel(..) |
        SetResponseBackpressure(..) |
        FetchRedirect(..) |
        SetCookieForUrl(..) |
        SetCookiesForUrl(..) |
        SetCookieForUrlAsync(..) |
        GetCookieStringForUrl(..) |
        GetCookiesForUrl(..) |
        GetCookieDataForUrlAsync(..) |
        GetAllCookieDataForUrlAsync(..) |
        DeleteCookies(..) |
        DeleteCookie(..) |
        NewCookieListener(..) |
        RemoveCookieListener(..) |
        ToFileManager(..) |
        TotalSizeOfInFlightKeepAliveRecords(..) => NetRequest::InPartition,
        // History state ids are not tied to a site (a session history entry can move
        // between partitions), so they live in the base state.
        GetHistoryState(..) | SetHistoryState(..) | RemoveHistoryStates(..) => NetRequest::History,
        NetworkMediator(_, origin) => NetRequest::Mediator {
            origin_site: origin_registered_domain_name(origin),
        },
        DeleteCookiesForSites(..) |
        DeleteSessionCookies(..) |
        ListCookies(..) |
        GetCacheEntries(..) |
        ClearCache(..) |
        EmbedderGetCookiesForUrl(..) |
        EmbedderSetCookieForUrl(..) |
        EmbedderClearCookies(..) |
        EmbedderClearSessionCookies(..) |
        Exit(..) |
        CollectMemoryReport(..) |
        RevokeTokenForFile(..) |
        RefreshTokenForFile(..) |
        StoreCacheToDisk(..) |
        GrantEventLoop { .. } |
        FromScript(..) => NetRequest::Forbidden,
    }
}

/// Whether a script event loop may send this kind of message at all (it then acts only inside
/// its own partition, see [`PartitionGroup::route`]).
pub fn script_may_send(msg: &CoreResourceMsg) -> bool {
    !matches!(classify(msg), NetRequest::Forbidden)
}

pub struct PartitionGroup {
    /// State of the unscoped sender; also the persisted state from before partitioning.
    pub base: Arc<HttpState>,
    private: bool,
    /// Partition of each event loop (verified in `isolation_core`).
    grants: NetGrants<ScriptEventLoopId, Host>,
    states: FxHashMap<PartitionKey, Arc<HttpState>>,
    storage_directory: PathBuf,
    cache_directory: PathBuf,
    ca_certificates: CACertificates<'static>,
    ignore_certificate_errors: bool,
    embedder_proxy: GenericEmbedderProxy<NetToEmbedderMsg>,
}

impl PartitionGroup {
    pub fn new(
        base: Arc<HttpState>,
        private: bool,
        storage_directory: PathBuf,
        cache_directory: PathBuf,
        ca_certificates: CACertificates<'static>,
        ignore_certificate_errors: bool,
        embedder_proxy: GenericEmbedderProxy<NetToEmbedderMsg>,
    ) -> Self {
        Self {
            base,
            private,
            grants: NetGrants::new(),
            states: Default::default(),
            storage_directory,
            cache_directory,
            ca_certificates,
            ignore_certificate_errors,
            embedder_proxy,
        }
    }

    /// First grant for a scope fixes its partition (top-level site, frame site).
    pub fn grant(
        &mut self,
        event_loop: ScriptEventLoopId,
        top_site: Option<Host>,
        site: Option<Host>,
    ) {
        self.grants.grant(event_loop, top_site, site);
    }

    pub fn partition_of(&self, event_loop: ScriptEventLoopId) -> Option<&PartitionKey> {
        self.grants.partition_of(event_loop)
    }

    pub fn all_states(&self) -> impl Iterator<Item = &Arc<HttpState>> {
        self.states.values()
    }

    /// State a script message must be processed with, or `None` to drop it.
    pub fn route(
        &mut self,
        event_loop: ScriptEventLoopId,
        msg: &CoreResourceMsg,
    ) -> Option<Arc<HttpState>> {
        let key = match self.grants.route(event_loop, &classify(msg)) {
            Route::Drop => return None,
            Route::Base => return Some(self.base.clone()),
            Route::Partition(key) => key.clone(),
        };
        Some(self.state_for(key))
    }

    fn state_for(&mut self, key: PartitionKey) -> Arc<HttpState> {
        if let Some(state) = self.states.get(&key) {
            return state.clone();
        }
        let state = Arc::new(self.new_state(&key));
        self.states.insert(key, state.clone());
        state
    }

    fn cookie_file(key: &PartitionKey) -> Option<String> {
        file_stem(key)
            .map(|stem| format!("cookie_jar_site_{stem}.json"))
    }

    fn new_state(&self, key: &PartitionKey) -> HttpState {
        let persist = !self.private;
        let cookie_jar = persist
            .then(|| Self::cookie_file(key))
            .flatten()
            .and_then(|name| servo_base::read_json_from_file(&self.storage_directory, &name).ok())
            .unwrap_or_else(|| CookieStorage::new(150));
        let assignment = match (persist, file_stem(key)) {
            (true, Some(stem)) => {
                let dir = self.cache_directory.join("partitions").join(stem);
                let _ = std::fs::create_dir_all(&dir);
                HttpCacheAssignment::Public(dir)
            },
            _ => HttpCacheAssignment::Private,
        };
        let override_manager = CertificateErrorOverrideManager::new();
        HttpState {
            // Seeded from the base list, then independent: a partition cannot learn
            // from, or teach, another partition's HSTS entries.
            hsts_list: RwLock::new(self.base.hsts_list.read().clone()),
            cookie_jar: RwLock::new(cookie_jar),
            auth_cache: RwLock::new(AuthCache::default()),
            cors_cache: RwLock::new(CorsCache::default()),
            history_states: RwLock::new(FxHashMap::default()),
            http_cache: HttpCache::new(assignment),
            client: create_http_client(create_tls_config(
                self.ca_certificates.clone(),
                self.ignore_certificate_errors,
                override_manager.clone(),
            )),
            override_manager,
            embedder_proxy: self.embedder_proxy.clone(),
        }
    }

    /// Write every public partition's cookie jar.
    pub fn persist(&self) {
        if self.private {
            return;
        }
        for (key, state) in &self.states {
            if let Some(name) = Self::cookie_file(key) {
                let jar = state.cookie_jar.read();
                servo_base::write_json_to_file(&*jar, &self.storage_directory, &name);
            }
        }
    }

    /// Unscoped (trusted) messages: effects on all partitions. Returns the message when the
    /// caller should still process it on the base state.
    pub fn trusted(&mut self, msg: CoreResourceMsg) -> Option<CoreResourceMsg> {
        match &msg {
            CoreResourceMsg::GrantEventLoop {
                event_loop,
                top_site,
                site,
            } => {
                self.grant(*event_loop, top_site.clone(), site.clone());
                return None;
            },
            CoreResourceMsg::ClearCache(_) => {
                self.states.values().for_each(|s| s.http_cache.clear());
            },
            CoreResourceMsg::DeleteCookiesForSites(sites, _) => {
                for s in self.states.values() {
                    s.cookie_jar.write().delete_cookies_for_sites(sites);
                }
            },
            CoreResourceMsg::DeleteSessionCookies(_)
            | CoreResourceMsg::EmbedderClearSessionCookies(_) => {
                for s in self.states.values() {
                    s.cookie_jar.write().clear_session_cookies();
                }
            },
            CoreResourceMsg::DeleteCookies(url, _) => {
                for s in self.states.values() {
                    s.cookie_jar.write().clear_storage(url.as_ref());
                }
            },
            CoreResourceMsg::EmbedderClearCookies(_) => {
                for s in self.states.values() {
                    s.cookie_jar.write().clear_storage(None);
                }
            },
            CoreResourceMsg::ListCookies(sender) => {
                let mut all: Vec<SiteDescriptor> = Vec::new();
                for s in std::iter::once(&self.base).chain(self.states.values()) {
                    let mut jar = s.cookie_jar.write();
                    jar.remove_all_expired_cookies();
                    for d in jar.cookie_site_descriptors() {
                        if !all.iter().any(|e| e.name == d.name) {
                            all.push(d);
                        }
                    }
                }
                sender.send_or_ignore(all);
                return None;
            },
            CoreResourceMsg::GetCacheEntries(sender) => {
                let all: Vec<_> = std::iter::once(&self.base)
                    .chain(self.states.values())
                    .flat_map(|s| s.http_cache.cache_entry_descriptors())
                    .collect();
                sender.send_or_ignore(all);
                return None;
            },
            CoreResourceMsg::EmbedderGetCookiesForUrl(operation_id, url, source) => {
                let mut cookies = Vec::new();
                for s in std::iter::once(&self.base).chain(self.states.values()) {
                    let mut jar = s.cookie_jar.write();
                    jar.remove_expired_cookies_for_url(url);
                    cookies.extend(jar.cookies_data_for_url(url, *source));
                }
                self.base.embedder_proxy.send(
                    NetToEmbedderMsg::EmbedderCookieOperationResponseWithCookies(
                        *operation_id,
                        cookies,
                    ),
                );
                return None;
            },
            CoreResourceMsg::Exit(_) => self.persist(),
            _ => {},
        }
        Some(msg)
    }
}

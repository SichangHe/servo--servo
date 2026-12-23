/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Network partitions: cookies, HTTP cache (memory and disk), auth cache, CORS cache, HSTS list,
//! connection pool and certificate overrides are kept per site.
//!
//! The partition of a request is derived here, from the grant the constellation sent for the
//! event loop whose channel the message arrived on ([`CoreResourceMsg::FromScript`]), never from
//! any field of the message. Messages from scripts that would reach across partitions
//! (listing or clearing everything, exiting, embedder operations, ...) are refused, and so are
//! those that act for an origin or ask for a response that the grant does not cover: what a
//! message claims is reduced to [`NetClaim`]s, which the verified `isolation_core` decides on.
//! Messages on the unscoped sender (constellation, embedder, tests) use the base state, except that
//! they set cookies in the first-party partition of the URL. The clear/list operations among them
//! also cover every partition.

use std::io;
use std::net::IpAddr;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use cookie::Cookie;
use http::HeaderMap;
use http::header::{COOKIE, HOST, ORIGIN};
use hyper_serde::Serde;
use isolation_core::{FetchClaim, NetClaim, NetGrants, NetRequest, Route};
use net_traits::blob_url_store::UrlWithBlobClaim;
use net_traits::filemanager_thread::{FileManagerThreadMsg, may_accept_paths_from_scripts};
use net_traits::pub_domains::{origin_registered_domain_name, registered_domain_name};
use net_traits::request::{Origin, RedirectMode, RequestBuilder, RequestClient, RequestMode};
use net_traits::response::ResponseInit;
use net_traits::{
    CookieSource, CoreResourceMsg, FetchChannels, FetchResponseMsg, NetworkError,
    ResourceFetchTiming, SiteDescriptor, WebSocketNetworkEvent,
};
use parking_lot::RwLock;
use rustc_hash::FxHashMap;
use serde::Serialize;
use serde::de::DeserializeOwned;
use servo_base::id::ScriptEventLoopId;
use servo_url::{Host, ImmutableOrigin, ServoUrl};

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
/// separates). `None` for opaque keys, and for hosts so long that no file can have such a name;
/// they are never persisted.
pub fn file_stem(key: &PartitionKey) -> Option<String> {
    let PartitionKey::Site(top, site) = key else {
        return None;
    };
    let stem = if top == site {
        site_stem(site)
    } else {
        format!("{}+{}", site_stem(top), site_stem(site))
    };
    (stem.len() <= 200).then_some(stem)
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

fn origin_claim(origin: &ImmutableOrigin) -> NetClaim<Host> {
    NetClaim::Origin(origin_registered_domain_name(origin))
}

fn fetch_origin_claim(origin: &Origin) -> Option<NetClaim<Host>> {
    match origin {
        Origin::Client => None,
        Origin::Origin(origin) => Some(origin_claim(origin)),
    }
}

/// `redirect`: the response that the request goes on from, if any. No wildcard: every new field
/// of a request must be considered here.
fn fetch_claims(
    request: &RequestBuilder,
    redirect: Option<&ResponseInit>,
    is_websocket: bool,
    document: Option<&ServoUrl>,
) -> Vec<NetClaim<Host>> {
    let RequestBuilder {
        url,
        url_list,
        mode,
        redirect_mode,
        origin,
        client,
        // `PartitionGroup::admit` removes the headers that scripts may not set.
        headers: _,
        // What servers are told about the request, and how. A document can have another URL than
        // its origin's as referrer: that of a style sheet.
        method: _,
        body: _,
        referrer: _,
        referrer_policy: _,
        user_activation: _,
        credentials_mode: _,
        use_url_credentials: _,
        destination: _,
        // Checks that the event loop has done on its own behalf, against its own document.
        unsafe_request: _,
        use_cors_preflight: _,
        policy_container: _,
        integrity_metadata: _,
        cryptographic_nonce_metadata: _,
        parser_metadata: _,
        is_internal_request: _,
        // Of the event loop's own partition.
        service_workers_mode: _,
        cache_mode: _,
        reload_navigation: _,
        history_navigation: _,
        // How the event loop itself gets the response.
        id: _,
        preload_id: _,
        synchronous: _,
        keep_alive: _,
        initiator: _,
        crash: _,
        backpressure_mode: _,
        // Set anew by main fetch, except for requests to the own origin.
        response_tainting: _,
        // Which webview shows prompts, and whose fetches are counted: known limitation.
        target_webview_id: _,
        pipeline_id: _,
    } = request;

    let navigates = *mode == RequestMode::Navigate;
    let mut claims = Vec::new();
    // This mode is not subject to the same-origin policy, so only for messages of a WebSocket.
    claims.push(NetClaim::Fact(
        matches!(mode, RequestMode::WebSocket { .. }) == is_websocket,
    ));
    // Whoever navigates follows redirects itself, so that every hop is checked.
    claims.push(NetClaim::Fact(
        !navigates || *redirect_mode == RedirectMode::Manual,
    ));
    claims.push(NetClaim::Fact(redirect.is_none() || navigates));

    // The origin of a navigation is that of its initiator. The event loop gets the response
    // whatever it says, and can only tell its own servers about it.
    if !navigates {
        claims.push(fetch_origin_claim(origin).unwrap_or(NetClaim::Fact(client.is_some())));
        if let Some(RequestClient {
            origin,
            preloaded_resources: _,
            policy_container: _,
            is_nested_browsing_context: _,
            insecure_requests_policy: _,
            upgrade_insecure_navigations_set: _,
            has_trustworthy_ancestor_origin: _,
            // The grant decides.
            network_partition_key: _,
        }) = client
        {
            claims.push(fetch_origin_claim(origin).unwrap_or(NetClaim::Fact(false)));
        }
    }

    // What is actually requested.
    let target = match redirect {
        Some(response) => response
            .location_url
            .as_ref()
            .and_then(|location| location.as_ref().ok())
            .cloned(),
        None => Some(url_list.last().unwrap_or(url)).map(UrlWithBlobClaim::url),
    };
    claims.push(match target {
        Some(target) => NetClaim::Fetch(FetchClaim {
            site: registered_domain_name(&target),
            is_document: document.is_some_and(|document| {
                let document = document.as_url();
                let target = target.as_url();
                document[..url::Position::AfterQuery] == target[..url::Position::AfterQuery]
            }),
            is_file: target.scheme() == "file",
            navigates,
        }),
        None => NetClaim::Fact(false),
    });
    claims
}

fn file_manager_claims(message: &FileManagerThreadMsg) -> Vec<NetClaim<Host>> {
    use FileManagerThreadMsg::*;
    match message {
        SelectFiles(_, request, _) => vec![
            origin_claim(&request.origin),
            // Otherwise, the user chooses.
            NetClaim::Fact(
                !request.accept_current_paths_for_testing || may_accept_paths_from_scripts(),
            ),
        ],
        ReadFile(_, _, origin) |
        PromoteMemory(_, _, _, origin) |
        AddSlicedURLEntry(_, _, _, origin) |
        DecRef(_, origin, _) |
        ActivateBlobURL(_, _, origin) |
        RevokeBlobURL(_, origin, _) => vec![origin_claim(origin)],
        // The ids of blobs are random.
        GetTokenForFile(..) | RevokeTokenForFile(..) => vec![],
    }
}

/// Reduce a script's message to what routing needs. The routing decision itself is
/// [`NetGrants::route`] in the verified `isolation_core`. `document`: the URL that the scope was
/// granted for.
pub fn classify(msg: &CoreResourceMsg, document: Option<&ServoUrl>) -> NetRequest<Host> {
    use CoreResourceMsg::*;
    let claims = match msg {
        Fetch(request, channels) => {
            let is_websocket = matches!(channels, FetchChannels::WebSocket { .. });
            fetch_claims(request, None, is_websocket, document)
        },
        FetchRedirect(request, response, _) => {
            fetch_claims(request, Some(response), false, document)
        },
        SetCookieForUrl(url, ..) |
        SetCookiesForUrl(url, ..) |
        SetCookieForUrlAsync(_, url, ..) |
        GetCookieStringForUrl(url, ..) |
        GetCookiesForUrl(url, ..) |
        GetCookieDataForUrlAsync(_, url, _) |
        GetAllCookieDataForUrlAsync(_, url, _) |
        DeleteCookies(Some(url), _) |
        DeleteCookie(url, _) |
        NewCookieListener(_, _, url) => vec![NetClaim::Owner(registered_domain_name(url))],
        NetworkMediator(_, origin) => {
            vec![NetClaim::Owner(origin_registered_domain_name(origin))]
        },
        ToFileManager(message) => file_manager_claims(message),
        // These name random ids, or what is in the partition anyway.
        Cancel(..) |
        SetResponseBackpressure(..) |
        RemoveCookieListener(..) |
        DeleteCookies(None, _) |
        GetHistoryState(..) |
        SetHistoryState(..) |
        RemoveHistoryStates(..) |
        TotalSizeOfInFlightKeepAliveRecords(..) => vec![],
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
        ScopeClosed(..) |
        FromScript(..) => return NetRequest::Forbidden,
    };
    NetRequest::InPartition(claims)
}

/// Whether a script event loop may send this kind of message at all (it then acts only inside
/// its own partition, see [`PartitionGroup::admit`]).
pub fn script_may_send(msg: &CoreResourceMsg) -> bool {
    !matches!(classify(msg, None), NetRequest::Forbidden)
}

/// Remove what scripts may not set, so that servers can rely on it.
fn remove_forbidden_headers(headers: &mut HeaderMap) {
    for name in [COOKIE, HOST, ORIGIN] {
        headers.remove(name);
    }
    let names: Vec<_> = headers
        .keys()
        .filter(|name| name.as_str().starts_with("sec-"))
        .cloned()
        .collect();
    for name in names {
        headers.remove(name);
    }
}

/// Answer a message that was refused, if its sender waits for more than the reply channel to
/// close.
fn refuse(msg: CoreResourceMsg) {
    match msg {
        CoreResourceMsg::Fetch(request, FetchChannels::ResponseMsg(callback)) |
        CoreResourceMsg::FetchRedirect(request, _, callback) => {
            let error = || NetworkError::ResourceLoadError("Refused".to_owned());
            let _ = callback.send(FetchResponseMsg::ProcessResponse(request.id, Err(error())));
            let _ = callback.send(FetchResponseMsg::ProcessResponseEOF(
                request.id,
                Err(error()),
                ResourceFetchTiming::new(net_traits::ResourceTimingType::None),
            ));
        },
        CoreResourceMsg::Fetch(_, FetchChannels::WebSocket { event_sender, .. }) => {
            let _ = event_sender.send(WebSocketNetworkEvent::Fail);
        },
        _ => {},
    }
}

const COOKIES_PER_SITE: usize = 150;

/// What the storage directory has for a partition: see [`partition_file`].
const COOKIE_JAR: &str = "cookie_jar_site_";
const HSTS_LIST: &str = "hsts_list_site_";
const AUTH_CACHE: &str = "auth_cache_site_";

fn partition_file(prefix: &str, stem: &str) -> String {
    format!("{prefix}{stem}.json")
}

/// Where all cookies were before partitioning.
const OLD_COOKIE_JAR: &str = "cookie_jar.json";
/// The cookies of no partition: see [`load_base_cookies`].
pub(crate) const BASE_COOKIE_JAR: &str = "cookie_jar_base.json";

/// Replace a file at once, so that a crash leaves either the old or the new one.
fn replace_json_file<T: Serialize>(data: &T, directory: &Path, name: &str) -> io::Result<()> {
    let temporary = directory.join(format!("{name}.new"));
    std::fs::write(&temporary, serde_json::to_vec_pretty(data)?)?;
    std::fs::rename(temporary, directory.join(name))
}

/// The cookies that are in no partition: those of URLs without a site that can be kept.
///
/// Pages only read partitions. So if there is a cookie file from before partitioning, first move
/// each of its cookies to the first-party partition of its site, for users to stay logged in. A
/// partition's own version of a cookie is newer. This happens once: the file is gone afterwards.
/// If it fails, the file stays for the next time.
pub(crate) fn load_base_cookies(directory: &Path) -> CookieStorage {
    let load = |name: &str| {
        let path = directory.join(name);
        let jar = path
            .exists()
            .then(|| servo_base::read_json_from_file(directory, name).ok());
        jar.flatten()
    };
    let new = || CookieStorage::new(COOKIES_PER_SITE);
    let mut base: CookieStorage = load(BASE_COOKIE_JAR).unwrap_or_else(new);
    let Some(mut old): Option<CookieStorage> = load(OLD_COOKIE_JAR) else {
        return base;
    };

    let mut migrate = || -> io::Result<()> {
        old.remove_all_expired_cookies();
        for (site, cookies) in old.take_sites() {
            let host = Host::Domain(site.clone());
            // Like the host of a URL, this is an IP address if it looks like one.
            let host = site.parse().map_or(host, |address| match address {
                IpAddr::V4(address) => Host::Ipv4(address),
                IpAddr::V6(address) => Host::Ipv6(address),
            });
            let stem = file_stem(&PartitionKey::Site(host.clone(), host));
            let Some(stem) = stem.filter(|_| !site.is_empty()) else {
                base.add_missing(site, cookies);
                continue;
            };
            let name = partition_file(COOKIE_JAR, &stem);
            let mut jar = load(&name).unwrap_or_else(new);
            jar.add_missing(site, cookies);
            replace_json_file(&jar, directory, &name)?;
        }
        replace_json_file(&base, directory, BASE_COOKIE_JAR)?;
        std::fs::remove_file(directory.join(OLD_COOKIE_JAR))
    };
    if let Err(error) = migrate() {
        log::error!("Could not move all cookies to their partitions: {error}");
    }
    base
}

pub struct PartitionGroup {
    /// State of the unscoped sender; also the persisted state from before partitioning, except
    /// for the cookies: see [`load_base_cookies`].
    pub base: Arc<HttpState>,
    private: bool,
    /// Partition of each event loop (verified in `isolation_core`).
    grants: NetGrants<ScriptEventLoopId, Host>,
    /// The URLs that these grants are for.
    documents: FxHashMap<ScriptEventLoopId, ServoUrl>,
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
            documents: Default::default(),
            states: Default::default(),
            storage_directory,
            cache_directory,
            ca_certificates,
            ignore_certificate_errors,
            embedder_proxy,
        }
    }

    /// First grant for a scope fixes its partition (top-level site, frame site) and document.
    pub fn grant(
        &mut self,
        event_loop: ScriptEventLoopId,
        top_site: Option<Host>,
        site: Option<Host>,
        document: Option<ServoUrl>,
        reads_files: bool,
    ) {
        if self.grants.partition_of(event_loop).is_some() {
            return;
        }
        let document_site = document.as_ref().and_then(registered_domain_name);
        self.grants
            .grant(event_loop, top_site, site, document_site, reads_files);
        if let Some(document) = document {
            self.documents.insert(event_loop, document);
        }
    }

    pub fn partition_of(&self, event_loop: ScriptEventLoopId) -> Option<&PartitionKey> {
        self.grants.partition_of(event_loop)
    }

    pub fn all_states(&self) -> impl Iterator<Item = &Arc<HttpState>> {
        self.states.values()
    }

    /// The message of a script and the state that it must be processed with, or `None` if it was
    /// refused.
    pub fn admit(
        &mut self,
        event_loop: ScriptEventLoopId,
        mut msg: CoreResourceMsg,
    ) -> Option<(CoreResourceMsg, Arc<HttpState>)> {
        let request = classify(&msg, self.documents.get(&event_loop));
        let key = match self.grants.route(event_loop, &request) {
            Route::Drop => {
                log::warn!("Refused net message from event loop {event_loop:?}");
                refuse(msg);
                return None;
            },
            Route::Partition(key) => key.clone(),
        };
        if let CoreResourceMsg::Fetch(request, _) | CoreResourceMsg::FetchRedirect(request, ..) =
            &mut msg
        {
            remove_forbidden_headers(&mut request.headers);
        }
        Some((msg, self.state_for(key)))
    }

    fn state_for(&mut self, key: PartitionKey) -> Arc<HttpState> {
        if let Some(state) = self.states.get(&key) {
            return state.clone();
        }
        let state = Arc::new(self.new_state(&key));
        self.states.insert(key, state.clone());
        state
    }

    /// What the storage directory has for this partition, if it is one that is kept.
    fn load<T: DeserializeOwned>(&self, prefix: &str, key: &PartitionKey) -> Option<T> {
        if self.private {
            return None;
        }
        let name = partition_file(prefix, &file_stem(key)?);
        servo_base::read_json_from_file(&self.storage_directory, &name).ok()
    }

    /// Names of the cookie files of partitions that nobody used in this session yet.
    fn unloaded_cookie_files(&self) -> Vec<String> {
        if self.private {
            return Vec::new();
        }
        let loaded: Vec<String> = self
            .states
            .keys()
            .filter_map(|key| Some(partition_file(COOKIE_JAR, &file_stem(key)?)))
            .collect();
        let Ok(entries) = std::fs::read_dir(&self.storage_directory) else {
            return Vec::new();
        };
        entries
            .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
            .filter(|name| name.starts_with(COOKIE_JAR) && name.ends_with(".json"))
            .filter(|name| !loaded.contains(name))
            .collect()
    }

    fn unloaded_cookie_jars(&self) -> Vec<CookieStorage> {
        self.unloaded_cookie_files()
            .iter()
            .filter_map(|name| servo_base::read_json_from_file(&self.storage_directory, name).ok())
            .collect()
    }

    /// Change the cookies of all partitions, also of those that are only on disk. What is on disk
    /// is up to date afterwards, so that nothing comes back, even after a crash.
    fn edit_cookies(&self, edit: impl Fn(&mut CookieStorage)) {
        for state in self.states.values() {
            edit(&mut state.cookie_jar.write());
        }
        for name in self.unloaded_cookie_files() {
            let jar =
                servo_base::read_json_from_file::<CookieStorage>(&self.storage_directory, &name);
            match jar {
                Ok(mut jar) => {
                    edit(&mut jar);
                    servo_base::write_json_to_file(&jar, &self.storage_directory, &name);
                },
                Err(_) => {
                    log::warn!("Removing the unreadable cookie file {name}");
                    let _ = std::fs::remove_file(self.storage_directory.join(&name));
                },
            }
        }
        self.persist();
    }

    fn cache_directory_of_partitions(&self) -> PathBuf {
        self.cache_directory.join("partitions")
    }

    /// Clear the HTTP caches of all partitions, also of those that are only on disk.
    fn clear_caches(&self) {
        self.states.values().for_each(|s| s.http_cache.clear());
        if self.private {
            return;
        }
        let loaded: Vec<String> = self.states.keys().filter_map(file_stem).collect();
        let Ok(entries) = std::fs::read_dir(self.cache_directory_of_partitions()) else {
            return;
        };
        for entry in entries.flatten() {
            let is_loaded = entry
                .file_name()
                .to_str()
                .is_some_and(|name| loaded.iter().any(|stem| stem == name));
            if !is_loaded && let Err(error) = std::fs::remove_dir_all(entry.path()) {
                log::warn!("Could not remove the cache {:?}: {error}", entry.path());
            }
        }
    }

    fn new_state(&self, key: &PartitionKey) -> HttpState {
        let cookie_jar = self
            .load(COOKIE_JAR, key)
            .unwrap_or_else(|| CookieStorage::new(COOKIES_PER_SITE));
        let hsts_list = self
            .load(HSTS_LIST, key)
            .unwrap_or_else(|| self.base.hsts_list.read().clone());
        let auth_cache: AuthCache = self.load(AUTH_CACHE, key).unwrap_or_default();
        let assignment = match (self.private, file_stem(key)) {
            (false, Some(stem)) => {
                let dir = self.cache_directory_of_partitions().join(stem);
                let _ = std::fs::create_dir_all(&dir);
                HttpCacheAssignment::Public(dir)
            },
            _ => HttpCacheAssignment::Private,
        };
        let override_manager = CertificateErrorOverrideManager::new();
        HttpState {
            // Seeded from the base list, then independent: a partition cannot learn
            // from, or teach, another partition's HSTS entries.
            hsts_list: RwLock::new(hsts_list),
            cookie_jar: RwLock::new(cookie_jar),
            auth_cache: RwLock::new(auth_cache),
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

    /// Write what every public partition keeps: its cookies, HSTS list and HTTP logins.
    pub fn persist(&self) {
        if self.private {
            return;
        }
        for (key, state) in &self.states {
            let Some(stem) = file_stem(key) else {
                continue;
            };
            let directory = &self.storage_directory;
            let file = |prefix| partition_file(prefix, &stem);
            let jar = state.cookie_jar.read();
            servo_base::write_json_to_file(&*jar, directory, &file(COOKIE_JAR));
            let hsts_list = state.hsts_list.read();
            servo_base::write_json_to_file(&*hsts_list, directory, &file(HSTS_LIST));
            let auth_cache = state.auth_cache.read();
            servo_base::write_json_to_file(&*auth_cache, directory, &file(AUTH_CACHE));
        }
    }

    /// The state that a page of `url` in its own tab uses; the base state if `url` has no site.
    fn first_party_state(&mut self, url: &ServoUrl) -> Arc<HttpState> {
        match registered_domain_name(url) {
            Some(site) => self.state_for(PartitionKey::Site(site.clone(), site)),
            None => self.base.clone(),
        }
    }

    /// The cookies for `url` in all partitions, the first-party one first.
    fn cookies_of_all_partitions(
        &self,
        url: &ServoUrl,
        source: CookieSource,
    ) -> Vec<Cookie<'static>> {
        let mut cookies = Vec::new();
        let mut add_cookies = |jar: &mut CookieStorage| {
            jar.remove_expired_cookies_for_url(url);
            cookies.extend(jar.cookies_data_for_url(url, source));
        };
        let first_party =
            registered_domain_name(url).map(|site| PartitionKey::Site(site.clone(), site));
        let (first, others): (Vec<_>, Vec<_>) = self
            .states
            .iter()
            .partition(|(key, _)| Some(*key) == first_party.as_ref());
        let states = first.into_iter().chain(others).map(|(_, state)| state);
        for state in states.chain([&self.base]) {
            add_cookies(&mut state.cookie_jar.write());
        }
        self.unloaded_cookie_jars().iter_mut().for_each(add_cookies);
        cookies
    }

    /// Unscoped (trusted) messages: effects on all partitions. Returns the message when the
    /// caller should still process it, and the state to do so on: the base state, unless the
    /// message is about one partition.
    pub fn trusted(&mut self, msg: CoreResourceMsg) -> Option<(CoreResourceMsg, Arc<HttpState>)> {
        match &msg {
            // Pages do not read the base state.
            CoreResourceMsg::SetCookieForUrl(url, ..) |
            CoreResourceMsg::SetCookiesForUrl(url, ..) |
            CoreResourceMsg::SetCookieForUrlAsync(_, url, ..) |
            CoreResourceMsg::EmbedderSetCookieForUrl(_, url, ..) => {
                let state = self.first_party_state(url);
                return Some((msg, state));
            },
            CoreResourceMsg::GrantEventLoop {
                event_loop,
                top_site,
                site,
                document,
                reads_files,
            } => {
                self.grant(
                    *event_loop,
                    top_site.clone(),
                    site.clone(),
                    document.clone(),
                    *reads_files,
                );
                return None;
            },
            CoreResourceMsg::ScopeClosed(event_loop) => {
                self.grants.forget(*event_loop);
                self.documents.remove(event_loop);
                self.states.remove(&PartitionKey::Opaque(*event_loop));
                return None;
            },
            CoreResourceMsg::RemoveHistoryStates(ids) => {
                for s in self.states.values() {
                    let mut states = s.history_states.write();
                    ids.iter().for_each(|id| {
                        states.remove(id);
                    });
                }
            },
            CoreResourceMsg::ClearCache(_) => self.clear_caches(),
            CoreResourceMsg::DeleteCookiesForSites(sites, _) => {
                self.edit_cookies(|jar| jar.delete_cookies_for_sites(sites));
            },
            CoreResourceMsg::DeleteSessionCookies(_) |
            CoreResourceMsg::EmbedderClearSessionCookies(_) => {
                self.edit_cookies(|jar| jar.clear_session_cookies());
            },
            CoreResourceMsg::DeleteCookies(url, _) => {
                self.edit_cookies(|jar| jar.clear_storage(url.as_ref()));
            },
            CoreResourceMsg::EmbedderClearCookies(_) => {
                self.edit_cookies(|jar| jar.clear_storage(None));
            },
            CoreResourceMsg::ListCookies(sender) => {
                let mut all: Vec<SiteDescriptor> = Vec::new();
                let mut add_sites = |jar: &mut CookieStorage| {
                    jar.remove_all_expired_cookies();
                    for d in jar.cookie_site_descriptors() {
                        if !all.iter().any(|e| e.name == d.name) {
                            all.push(d);
                        }
                    }
                };
                for s in std::iter::once(&self.base).chain(self.states.values()) {
                    add_sites(&mut s.cookie_jar.write());
                }
                self.unloaded_cookie_jars().iter_mut().for_each(add_sites);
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
            CoreResourceMsg::GetCookiesForUrl(url, sender, source) => {
                let cookies = self.cookies_of_all_partitions(url, *source);
                sender.send_or_ignore(cookies.into_iter().map(Serde).collect());
                return None;
            },
            CoreResourceMsg::EmbedderGetCookiesForUrl(operation_id, url, source) => {
                let cookies = self.cookies_of_all_partitions(url, *source);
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
        Some((msg, self.base.clone()))
    }
}

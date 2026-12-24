/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

use isolation_core::{ScopeGrant, WebviewGrant};
use log::warn;
use malloc_size_of::malloc_size_of_is_0;
use serde::{Deserialize, Serialize};
use servo_base::generic_channel::{self, GenericCallback, GenericSend, GenericSender, SendResult};
use servo_base::id::{ScriptEventLoopId, WebViewId};
use servo_url::{Host, ImmutableOrigin};

use crate::cache_storage::CacheStorageThreadMessage;
use crate::client_storage::ClientStorageThreadMessage;
use crate::indexeddb::IndexedDBThreadMsg;
use crate::webstorage_thread::{OriginDescriptor, WebStorageThreadMsg, WebStorageType};

pub mod cache_storage;
pub mod client_storage;
pub mod indexeddb;
pub mod webstorage_thread;

/// Whose sender a message to a storage thread came through: the scope of a document or worker,
/// and the partition that the constellation gave it (`None`: opaque, no storage). Only its
/// verified [`isolation_core::GrantLedger`] makes these. [`ScopeGrant::key_part`] says which
/// storage of an origin it may use.
pub type StorageScope = ScopeGrant<ScriptEventLoopId, Host>;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct StorageThreads {
    client_storage_thread: GenericSender<ClientStorageThreadMessage>,
    idb_thread: GenericSender<IndexedDBThreadMsg>,
    web_storage_thread: GenericSender<WebStorageThreadMsg>,
    cache_storage_thread: GenericSender<CacheStorageThreadMessage>,
}

impl StorageThreads {
    pub fn new(
        client_storage_thread: GenericSender<ClientStorageThreadMessage>,
        idb_thread: GenericSender<IndexedDBThreadMsg>,
        web_storage_thread: GenericSender<WebStorageThreadMsg>,
        cache_storage_thread: GenericSender<CacheStorageThreadMessage>,
    ) -> StorageThreads {
        StorageThreads {
            client_storage_thread,
            idb_thread,
            web_storage_thread,
            cache_storage_thread,
        }
    }

    /// Constellation only: the senders of a pipeline, after telling web storage which webviews they
    /// may name.
    pub fn granted(
        &self,
        scope: &StorageScope,
        webviews: Vec<WebviewGrant<ScriptEventLoopId, WebViewId, Host>>,
    ) -> StorageThreads {
        for grant in webviews {
            self.grant_webview(grant);
        }
        self.scoped_to(scope.clone())
    }

    /// Constellation only: a scope may name one more webview to web storage.
    pub fn grant_webview(&self, grant: WebviewGrant<ScriptEventLoopId, WebViewId, Host>) {
        if let Err(error) = self
            .web_storage_thread
            .send(WebStorageThreadMsg::Grant(grant))
        {
            warn!("Failed to grant web storage access: {error:?}");
        }
    }

    /// Copy whose senders all belong to `scope`, and stamp every message with it. So the storage
    /// threads learn who sent a message, and which partition that is, from the sender, never from
    /// the message. For web storage, the partition is in [`WebStorageThreadMsg::Grant`]s, which
    /// also name webviews; they are forgotten when every copy of the new sender is dropped.
    pub fn scoped_to(&self, scope: StorageScope) -> StorageThreads {
        let event_loop = scope.scope();
        let (client_scope, idb_scope, cache_scope) = (scope.clone(), scope.clone(), scope);
        StorageThreads {
            client_storage_thread: self.client_storage_thread.stamped(
                move |msg| {
                    ClientStorageThreadMessage::FromScript(client_scope.clone(), Box::new(msg))
                },
                None,
            ),
            idb_thread: self.idb_thread.stamped(
                move |msg| IndexedDBThreadMsg::FromScript(idb_scope.clone(), Box::new(msg)),
                None,
            ),
            web_storage_thread: self.web_storage_thread.stamped(
                move |msg| WebStorageThreadMsg::FromScript(event_loop, Box::new(msg)),
                Some(WebStorageThreadMsg::ScopeClosed(event_loop)),
            ),
            cache_storage_thread: self.cache_storage_thread.stamped(
                move |msg| {
                    CacheStorageThreadMessage::FromScript(cache_scope.clone(), Box::new(msg))
                },
                None,
            ),
        }
    }

    pub fn persisted(
        &self,
        origin: ImmutableOrigin,
        sender: GenericCallback<Result<bool, String>>,
    ) -> SendResult {
        self.client_storage_thread
            .send(ClientStorageThreadMessage::Persisted { origin, sender })
    }

    pub fn persist(
        &self,
        origin: ImmutableOrigin,
        permission_granted: bool,
        sender: GenericCallback<Result<bool, String>>,
    ) -> SendResult {
        self.client_storage_thread
            .send(ClientStorageThreadMessage::Persist {
                origin,
                permission_granted,
                sender,
            })
    }

    pub fn estimate(
        &self,
        origin: ImmutableOrigin,
        sender: GenericCallback<Result<(u64, u64), String>>,
    ) -> SendResult {
        self.client_storage_thread
            .send(ClientStorageThreadMessage::Estimate { origin, sender })
    }

    // TODO: Consider changing to `webstorage_sites`
    pub fn webstorage_origins(&self, storage_type: WebStorageType) -> Vec<OriginDescriptor> {
        let (sender, receiver) = generic_channel::channel().unwrap();
        let _ = self
            .web_storage_thread
            .send(WebStorageThreadMsg::ListOrigins(sender, storage_type));
        receiver.recv().unwrap()
    }

    pub fn clear_webstorage_for_sites(&self, storage_type: WebStorageType, sites: &[&str]) {
        let sites = sites.iter().map(|site| site.to_string()).collect();
        let (sender, receiver) = generic_channel::channel().unwrap();
        let _ = self
            .web_storage_thread
            .send(WebStorageThreadMsg::ClearDataForSites(
                sender,
                storage_type,
                sites,
            ));
        let _ = receiver.recv();
    }
}

impl GenericSend<ClientStorageThreadMessage> for StorageThreads {
    fn send(&self, msg: ClientStorageThreadMessage) -> SendResult {
        self.client_storage_thread.send(msg)
    }

    fn sender(&self) -> GenericSender<ClientStorageThreadMessage> {
        self.client_storage_thread.clone()
    }
}

impl GenericSend<IndexedDBThreadMsg> for StorageThreads {
    fn send(&self, msg: IndexedDBThreadMsg) -> SendResult {
        self.idb_thread.send(msg)
    }

    fn sender(&self) -> GenericSender<IndexedDBThreadMsg> {
        self.idb_thread.clone()
    }
}

impl GenericSend<WebStorageThreadMsg> for StorageThreads {
    fn send(&self, msg: WebStorageThreadMsg) -> SendResult {
        self.web_storage_thread.send(msg)
    }

    fn sender(&self) -> GenericSender<WebStorageThreadMsg> {
        self.web_storage_thread.clone()
    }
}

impl GenericSend<CacheStorageThreadMessage> for StorageThreads {
    fn send(&self, msg: CacheStorageThreadMessage) -> SendResult {
        self.cache_storage_thread.send(msg)
    }

    fn sender(&self) -> GenericSender<CacheStorageThreadMessage> {
        self.cache_storage_thread.clone()
    }
}

// Ignore the sub-fields
malloc_size_of_is_0!(StorageThreads);

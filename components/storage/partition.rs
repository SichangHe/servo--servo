/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! What documents and workers may ask of the client storage, IndexedDB and Cache API threads.
//!
//! Each message of theirs carries the scope that sent it ([`StorageScope`]), with the partition
//! that the constellation gave that scope. The functions here only find the origin that a message
//! names, `None` if no script may send such a message; the verified
//! [`isolation_core::storage_key_part`] decides whether the scope may use the storage of that
//! origin, and gives the top-level part of its key.
//!
//! The matches are exhaustive on purpose: whoever adds a message or a field must decide here.

use log::warn;
use net_traits::pub_domains::origin_registered_domain_name;
use servo_url::ImmutableOrigin;
use storage_traits::StorageScope;
use storage_traits::cache_storage::CacheStorageThreadMessage;
use storage_traits::client_storage::ClientStorageThreadMessage;
use storage_traits::indexeddb::{IndexedDBThreadMsg, SyncOperation};

/// The top-level part of the storage key for a message of `scope` that names `origin`, or `None`
/// if the message is refused.
fn admit(scope: &StorageScope, origin: Option<&ImmutableOrigin>) -> Option<Option<String>> {
    let key_part = origin.and_then(|origin| {
        let top = scope.key_part(&origin_registered_domain_name(origin))?;
        Some(top.map(|top| top.to_string()))
    });
    if key_part.is_none() {
        warn!(
            "Refusing a storage message of {:?} outside its partition",
            scope.scope()
        );
    }
    key_part
}

pub(crate) fn admit_client_storage(
    scope: &StorageScope,
    message: &ClientStorageThreadMessage,
) -> Option<Option<String>> {
    let origin = match message {
        ClientStorageThreadMessage::Persisted { origin, sender: _ } |
        ClientStorageThreadMessage::Persist {
            origin,
            // This only concerns the storage of the origin itself.
            permission_granted: _,
            sender: _,
        } |
        ClientStorageThreadMessage::Estimate { origin, sender: _ } => Some(origin),
        // A bottle is a number that anybody could guess, and the reply has an unscoped sender.
        ClientStorageThreadMessage::ObtainBottleMap { .. } |
        ClientStorageThreadMessage::CreateDatabase { .. } |
        ClientStorageThreadMessage::DeleteDatabase { .. } |
        ClientStorageThreadMessage::Exit(..) |
        ClientStorageThreadMessage::FromScript(..) => None,
    };
    admit(scope, origin)
}

pub(crate) fn admit_cache_storage(
    scope: &StorageScope,
    message: &CacheStorageThreadMessage,
) -> Option<Option<String>> {
    let origin = match message {
        CacheStorageThreadMessage::HasCache {
            origin,
            cache_name: _,
            callback: _,
        } |
        CacheStorageThreadMessage::OpenCache {
            origin,
            cache_name: _,
            callback: _,
        } |
        CacheStorageThreadMessage::Keys {
            origin,
            cache_name: _,
            callback: _,
        } |
        CacheStorageThreadMessage::DeleteCache {
            origin,
            cache_name: _,
            callback: _,
        } |
        CacheStorageThreadMessage::CacheNames {
            origin,
            callback: _,
        } => Some(origin),
        CacheStorageThreadMessage::Exit(..) | CacheStorageThreadMessage::FromScript(..) => None,
    };
    admit(scope, origin)
}

pub(crate) fn admit_indexeddb(
    scope: &StorageScope,
    message: &IndexedDBThreadMsg,
) -> Option<Option<String>> {
    // Names, versions and numbers only select something among the databases of the origin in the
    // partition: there is a separate manager for each partition.
    let origin = match message {
        IndexedDBThreadMsg::Sync(operation) => match operation {
            SyncOperation::GetDatabases(_, origin) |
            SyncOperation::UpgradeVersion(_, origin, _, _, _) |
            SyncOperation::GetObjectStore(_, origin, _, _) |
            SyncOperation::Commit(_, origin, _, _) |
            SyncOperation::Abort(_, origin, _, _) |
            SyncOperation::UpgradeTransactionFinished {
                origin,
                db_name: _,
                txn: _,
                committed: _,
            } |
            SyncOperation::RequestHandled {
                origin,
                db_name: _,
                txn: _,
                request_id: _,
            } |
            SyncOperation::CreateTransaction {
                sender: _,
                origin,
                db_name: _,
                mode: _,
                scope: _,
            } |
            SyncOperation::TxnMaybeCommit {
                origin,
                db_name: _,
                txn: _,
            } |
            SyncOperation::TransactionFinished {
                origin,
                db_name: _,
                txn: _,
            } |
            SyncOperation::CloseDatabase(origin, _, _) |
            SyncOperation::OpenDatabase(_, origin, _, _, _) |
            SyncOperation::DeleteDatabase(_, origin, _, _) |
            SyncOperation::Version(_, origin, _) |
            SyncOperation::AbortPendingUpgrades {
                pending_upgrades: _,
                origin,
            } |
            SyncOperation::NotifyEndOfVersionChange {
                id: _,
                name: _,
                old_version: _,
                origin,
            } => Some(origin),
            SyncOperation::Exit(_) => None,
        },
        IndexedDBThreadMsg::Async(origin, _, _, _, _, _, _) => Some(origin),
        IndexedDBThreadMsg::AsyncSchemaOperation {
            origin,
            database_name: _,
            store_name: _,
            operation: _,
            transaction_serial_number: _,
        } => Some(origin),
        IndexedDBThreadMsg::EngineTxnBatchComplete { .. } |
        IndexedDBThreadMsg::CollectMemoryReport(..) |
        IndexedDBThreadMsg::FromScript(..) |
        IndexedDBThreadMsg::InPartition(..) => None,
    };
    admit(scope, origin)
}

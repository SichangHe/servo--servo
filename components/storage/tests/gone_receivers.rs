/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! All pages share the storage threads, so these must go on if a page does not wait for its
//! reply, as when its thread ends.

use std::time::Duration;

use profile::mem as profile_mem;
use profile_traits::generic_callback::GenericCallback as ProfiledCallback;
use profile_traits::time::ProfilerChan;
use serde::{Deserialize, Serialize};
use servo_base::generic_channel::{
    self, GenericCallback, GenericReceiver, GenericSend, GenericSender,
};
use servo_base::id::{
    BrowsingContextId, PipelineNamespace, PipelineNamespaceId, TEST_WEBVIEW_ID, WebViewId,
};
use servo_url::{ImmutableOrigin, ServoUrl};
use storage::DataDirectory;
use storage_traits::StorageThreads;
use storage_traits::cache_storage::CacheStorageThreadMessage;
use storage_traits::client_storage::{
    ClientStorageThreadHandle, ClientStorageThreadMessage, StorageIdentifier, StorageType,
};
use storage_traits::indexeddb::{IndexedDBThreadMsg, IndexedDBTxnMode, SyncOperation};
use storage_traits::webstorage_thread::{WebStorageThreadMsg, WebStorageType};
use uuid::Uuid;

fn start() -> (DataDirectory, StorageThreads, ImmutableOrigin) {
    let directory = DataDirectory::temporary_with_fallback(None);
    let (_, threads) =
        storage::new_storage_threads(profile_mem::Profiler::create(), &directory, &directory);
    let origin = ServoUrl::parse("https://a.test").unwrap().origin();
    (directory, threads, origin)
}

trait Message: for<'de> Deserialize<'de> + Serialize + Send + 'static {}
impl<T: for<'de> Deserialize<'de> + Serialize + Send + 'static> Message for T {}

/// A sender whose receiver is gone.
fn gone<T: Message>() -> GenericSender<T> {
    generic_channel::channel().unwrap().0
}

/// The same for a callback.
fn gone_callback<T: Message>() -> GenericCallback<T> {
    GenericCallback::new_blocking().unwrap().0
}

fn reply<T: Message>(receiver: GenericReceiver<T>) -> T {
    receiver
        .try_recv_timeout(Duration::from_secs(10))
        .unwrap_or_else(|_| panic!("the thread does not reply"))
}

#[test]
fn web_storage_survives_gone_receivers() {
    use WebStorageThreadMsg::*;
    let (_directory, threads, origin) = start();
    let send = |message: WebStorageThreadMsg| threads.send(message).expect("the thread is gone");
    let origin = || origin.clone();
    let name = || "name".to_owned();
    let view = TEST_WEBVIEW_ID;
    for kind in [WebStorageType::Local, WebStorageType::Session] {
        let item = || {
            let (sender, receiver) = generic_channel::channel().unwrap();
            send(GetItem(sender, kind, view, origin(), name()));
            reply(receiver)
        };
        // New, the same again, and too long. What the page asked for is done nevertheless.
        for value in ["value".to_owned(), "value".to_owned(), "x".repeat(6 << 20)] {
            send(SetItem(gone(), kind, view, origin(), name(), value));
            assert_eq!(item().as_deref(), Some("value"));
        }
        send(Length(gone(), kind, view, origin()));
        send(Key(gone(), kind, view, origin(), 0));
        send(Keys(gone(), kind, view, origin()));
        send(GetItem(gone(), kind, view, origin(), name()));
        send(RemoveItem(gone(), kind, view, origin(), name()));
        assert_eq!(item(), None);
        send(Clear(gone(), kind, view, origin()));
        send(ListOrigins(gone(), kind));
        send(ClearDataForSites(gone(), kind, vec!["a.test".to_owned()]));
        assert_eq!(item(), None);
    }
    PipelineNamespace::install(PipelineNamespaceId(1));
    let dest = WebViewId::mock_for_testing(BrowsingContextId::new());
    send(Clone {
        sender: gone(),
        src: view,
        dest,
    });
    let (sender, receiver) = generic_channel::channel().unwrap();
    send(ListOrigins(sender, WebStorageType::Local));
    reply(receiver);
}

#[test]
fn indexeddb_survives_gone_receivers() {
    use SyncOperation::*;
    let (_directory, threads, origin) = start();
    let send = |operation| {
        threads
            .send(IndexedDBThreadMsg::Sync(operation))
            .expect("the thread is gone")
    };
    let origin = || origin.clone();
    let id = Uuid::new_v4;
    fn callback<T: Message>() -> ProfiledCallback<T> {
        ProfiledCallback::new_blocking(ProfilerChan(None))
            .unwrap()
            .0
    }
    send(OpenDatabase(
        callback(),
        origin(),
        "name".to_owned(),
        None,
        id(),
    ));
    for database in ["name", "missing"] {
        let name = || database.to_owned();
        send(Version(gone(), origin(), name()));
        send(GetObjectStore(gone(), origin(), name(), "store".to_owned()));
        send(UpgradeVersion(gone(), origin(), name(), 0, 5));
        send(CreateTransaction {
            sender: gone(),
            origin: origin(),
            db_name: name(),
            mode: IndexedDBTxnMode::Readonly,
            scope: vec![],
        });
        send(Commit(callback(), origin(), name(), 1));
        send(Abort(callback(), origin(), name(), 1));
        send(DeleteDatabase(callback(), origin(), name(), id()));
    }
    send(GetDatabases(callback(), origin()));
    let (sender, receiver) = ProfiledCallback::new_blocking(ProfilerChan(None)).unwrap();
    send(GetDatabases(sender, origin()));
    receiver.recv().unwrap().unwrap();
}

#[test]
fn cache_storage_survives_gone_receivers() {
    use CacheStorageThreadMessage::*;
    let (_directory, threads, origin) = start();
    let (last_callback, receiver) = GenericCallback::new_blocking().unwrap();
    let origin = || origin.clone();
    let cache_name = || "name".to_owned();
    let callback = gone_callback;
    for message in [
        OpenCache {
            cache_name: cache_name(),
            callback: callback(),
            origin: origin(),
        },
        HasCache {
            cache_name: cache_name(),
            callback: callback(),
            origin: origin(),
        },
        Keys {
            cache_name: cache_name(),
            callback: callback(),
            origin: origin(),
        },
        DeleteCache {
            cache_name: cache_name(),
            callback: callback(),
            origin: origin(),
        },
        CacheNames {
            callback: callback(),
            origin: origin(),
        },
        CacheNames {
            callback: last_callback,
            origin: origin(),
        },
    ] {
        threads.send(message).expect("the thread is gone");
    }
    reply(receiver);
}

#[test]
fn client_storage_survives_gone_receivers() {
    use ClientStorageThreadMessage::*;
    let (_directory, threads, origin) = start();
    let handle =
        ClientStorageThreadHandle::new(GenericSend::<ClientStorageThreadMessage>::sender(&threads));
    let bottle = || {
        handle.obtain_a_storage_bottle_map(
            StorageType::Local,
            None,
            StorageIdentifier::IndexedDB,
            origin.clone(),
        )
    };
    drop(bottle());
    let bottle_id = reply(bottle()).unwrap().bottle_id;
    let name = || "name".to_owned();
    for message in [
        CreateDatabase {
            bottle_id,
            name: name(),
            sender: gone(),
        },
        DeleteDatabase {
            bottle_id,
            name: name(),
            sender: gone(),
        },
        Persisted {
            origin: origin.clone(),
            sender: gone_callback(),
        },
        Persist {
            origin: origin.clone(),
            permission_granted: true,
            sender: gone_callback(),
        },
        Estimate {
            origin: origin.clone(),
            sender: gone_callback(),
        },
    ] {
        handle.send(message).expect("the thread is gone");
    }
    reply(bottle()).unwrap();
}

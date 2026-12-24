/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! What documents get from the storage threads, whatever they send: the partition is in the stamp
//! of their senders.

use isolation_core::{DocumentPlan, GrantLedger};
use profile::mem as profile_mem;
use profile_traits::generic_callback::GenericCallback as ProfiledCallback;
use profile_traits::time::ProfilerChan;
use servo_base::generic_channel::{self, GenericCallback, GenericSend};
use servo_base::id::ScriptEventLoopId;
use servo_url::{Host, ImmutableOrigin, ServoUrl};
use storage::DataDirectory;
use storage_traits::cache_storage::{CacheStorageThreadMessage, CacheStorageThreadResponse};
use storage_traits::client_storage::{
    ClientStorageThreadHandle, ClientStorageThreadMessage, StorageIdentifier, StorageType,
};
use storage_traits::indexeddb::{ConnectionMsg, IndexedDBThreadMsg, SyncOperation};
use storage_traits::{StorageScope, StorageThreads};
use uuid::Uuid;

fn origin(url: &str) -> ImmutableOrigin {
    ServoUrl::parse(url).unwrap().origin()
}

fn site(name: &str) -> Option<Host> {
    (name != "opaque").then(|| Host::Domain(name.to_owned()))
}

/// A grant for `scope`, made as in the constellation: for a frame of site `site` in a page of
/// site `top`.
fn issue(scope: ScriptEventLoopId, top: Option<Host>, site: Option<Host>) -> StorageScope {
    let mut ledger = GrantLedger::<_, u8, u8, (), (), _>::new(false);
    let event_loop = ScriptEventLoopId::new();
    ledger.add_loop(event_loop, 0, false).unwrap();
    let page = DocumentPlan::load(None, false, false, None, top);
    let page_scope = ScriptEventLoopId::new();
    ledger
        .open(event_loop, 0, ((), ()), page_scope, page)
        .unwrap();
    let frame = DocumentPlan::load(Some(0), false, false, None, site);
    let grant = ledger.open(event_loop, 1, ((), ()), scope, frame);
    grant.unwrap().scope_for(event_loop).unwrap().clone()
}

struct Test {
    threads: StorageThreads,
    _directory: DataDirectory,
}

impl Test {
    fn new() -> Self {
        let directory = DataDirectory::temporary_with_fallback(None);
        let (_, threads) =
            storage::new_storage_threads(profile_mem::Profiler::create(), &directory, &directory);
        Self {
            threads,
            _directory: directory,
        }
    }

    fn scope(&self, top: &str, frame: &str) -> StorageThreads {
        self.threads
            .scoped_to(issue(ScriptEventLoopId::new(), site(top), site(frame)))
    }
}

/// Names of the caches of `origin`, after opening one called `name`; `None` if refused.
fn open_cache(
    threads: &StorageThreads,
    origin: &ImmutableOrigin,
    name: &str,
) -> Option<Vec<String>> {
    let (callback, answer) = GenericCallback::new_blocking().unwrap();
    let message = CacheStorageThreadMessage::OpenCache {
        cache_name: name.to_owned(),
        callback,
        origin: origin.clone(),
    };
    threads.send(message).unwrap();
    match answer.recv() {
        Ok(CacheStorageThreadResponse::OpenCacheResult { result, .. }) => result.unwrap(),
        Ok(other) => panic!("{other:?}"),
        Err(_) => {},
    }
    let (callback, answer) = GenericCallback::new_blocking().unwrap();
    let message = CacheStorageThreadMessage::CacheNames {
        origin: origin.clone(),
        callback,
    };
    threads.send(message).unwrap();
    match answer.recv() {
        Ok(CacheStorageThreadResponse::CacheNames(names)) => Some(names),
        Ok(other) => panic!("{other:?}"),
        Err(_) => None,
    }
}

/// Names of the databases of `origin`, after opening one called `name`; `None` if refused.
fn open_database(
    threads: &StorageThreads,
    origin: &ImmutableOrigin,
    name: &str,
) -> Option<Vec<String>> {
    let send = |operation| {
        threads
            .send(IndexedDBThreadMsg::Sync(operation))
            .expect("IndexedDB thread is gone")
    };
    let (sender, connection) = ProfiledCallback::new_blocking(ProfilerChan(None)).unwrap();
    let id = Uuid::new_v4();
    send(SyncOperation::OpenDatabase(
        sender,
        origin.clone(),
        name.to_owned(),
        None,
        id,
    ));
    if let Ok(message) = connection.recv() {
        match message {
            ConnectionMsg::Upgrade { transaction, .. } => {
                send(SyncOperation::UpgradeTransactionFinished {
                    origin: origin.clone(),
                    db_name: name.to_owned(),
                    txn: transaction,
                    committed: true,
                })
            },
            // It is there already.
            ConnectionMsg::Connection { .. } => {},
            message => panic!("{message:?}"),
        }
    }
    let (sender, databases) = ProfiledCallback::new_blocking(ProfilerChan(None)).unwrap();
    send(SyncOperation::GetDatabases(sender, origin.clone()));
    let databases = databases.recv().ok()?.unwrap();
    let mut names: Vec<_> = databases.into_iter().map(|info| info.name).collect();
    names.sort();
    Some(names)
}

/// The bytes that `origin` uses; `None` if refused.
fn usage(threads: &StorageThreads, origin: &ImmutableOrigin) -> Option<u64> {
    let (sender, answer) = GenericCallback::new_blocking().unwrap();
    threads.estimate(origin.clone(), sender).unwrap();
    Some(answer.recv().ok()?.unwrap().0)
}

type Open = fn(&StorageThreads, &ImmutableOrigin, &str) -> Option<Vec<String>>;

#[test]
fn storage_is_partitioned_by_scope() {
    let test = Test::new();
    let a = origin("https://a.test");
    for open in [open_cache as Open, open_database] {
        let names = |names: &[&str]| Some(names.iter().map(|name| (*name).to_owned()).collect());
        let tab = test.scope("a.test", "a.test");
        let in_b = test.scope("b.test", "a.test");
        assert_eq!(open(&tab, &a, "tab"), names(&["tab"]));
        // Neither another top-level site nor another site gets at it.
        assert_eq!(open(&in_b, &a, "in b"), names(&["in b"]));
        assert_eq!(
            open(&test.scope("c.test", "a.test"), &a, "in c"),
            names(&["in c"])
        );
        for (top, frame) in [
            ("b.test", "b.test"),
            ("a.test", "b.test"),
            ("opaque", "a.test"),
            ("a.test", "opaque"),
            ("opaque", "opaque"),
        ] {
            assert_eq!(
                open(&test.scope(top, frame), &a, "x"),
                None,
                "{top}, {frame}"
            );
        }
        // Another document of the same partition does.
        let another = test.scope("b.test", "a.test");
        assert_eq!(open(&another, &a, "in b"), names(&["in b"]));
        // The trusted sender uses the first-party partition.
        assert_eq!(open(&test.threads, &a, "tab"), names(&["tab"]));
        // No origin that a document can name has storage if it is opaque.
        let opaque = ImmutableOrigin::new_opaque();
        assert_eq!(open(&tab, &opaque, "x"), None);
    }

    let tab = usage(&test.scope("a.test", "a.test"), &a).unwrap();
    assert!(tab > 0);
    assert_eq!(usage(&test.scope("d.test", "a.test"), &a), Some(0));
    assert_eq!(usage(&test.scope("b.test", "b.test"), &a), None);
}

/// Bottles and database files belong to nobody that these messages name, and the rest is not for
/// scripts at all.
#[test]
fn internal_messages_are_refused() {
    let test = Test::new();
    let a = origin("https://a.test");
    assert!(open_database(&test.scope("a.test", "a.test"), &a, "secret").is_some());
    let threads = test.scope("a.test", "a.test");
    let handle =
        ClientStorageThreadHandle::new(GenericSend::<ClientStorageThreadMessage>::sender(&threads));
    let bottle = handle.obtain_a_storage_bottle_map(
        StorageType::Local,
        None,
        StorageIdentifier::IndexedDB,
        a.clone(),
    );
    assert!(bottle.recv().is_err());
    for bottle in 0..5 {
        let created = handle.create_database(bottle, "secret".to_owned());
        assert!(created.recv().is_err());
        assert!(
            handle
                .delete_database(bottle, "secret".to_owned())
                .recv()
                .is_err()
        );
    }

    let (sender, exited) = generic_channel::channel().unwrap();
    threads
        .send(ClientStorageThreadMessage::Exit(sender))
        .unwrap();
    assert!(exited.recv().is_err());
    let (sender, exited) = generic_channel::channel().unwrap();
    threads
        .send(CacheStorageThreadMessage::Exit(sender))
        .unwrap();
    assert!(exited.recv().is_err());
    let (sender, exited) = generic_channel::channel().unwrap();
    threads
        .send(IndexedDBThreadMsg::Sync(SyncOperation::Exit(sender)))
        .unwrap();
    assert!(exited.recv().is_err());
    // A stamp inside of the real one.
    let forged = IndexedDBThreadMsg::FromScript(
        issue(ScriptEventLoopId::new(), site("b.test"), site("b.test")),
        Box::new({
            let (sender, answer) = ProfiledCallback::new_blocking(ProfilerChan(None)).unwrap();
            std::thread::spawn(move || assert!(answer.recv().is_err()));
            IndexedDBThreadMsg::Sync(SyncOperation::GetDatabases(
                sender,
                origin("https://b.test"),
            ))
        }),
    );
    threads.send(forged).unwrap();
    assert!(
        open_database(&threads, &a, "secret").is_some(),
        "a thread is gone"
    );
}

/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

use isolation_core::{DocumentPlan, GrantLedger, WebviewGrant};
use net_traits::pub_domains::registered_domain_name;
use profile::mem as profile_mem;
use servo_base::generic_channel as base_channel;
use servo_base::generic_channel::GenericSend;
use servo_base::id::{ScriptEventLoopId, TEST_WEBVIEW_ID, WebViewId};
use servo_default_resources as _;
use servo_url::{Host, ImmutableOrigin, ServoUrl};
use storage::DataDirectory;
use storage_traits::StorageThreads;
use storage_traits::webstorage_thread::{WebStorageThreadMsg, WebStorageType};

pub(crate) struct WebStorageTest {
    data_directory: Option<DataDirectory>,
    private_data_directory: Option<DataDirectory>,
    threads: StorageThreads,
    private: bool,
}

impl WebStorageTest {
    pub(crate) fn create_threads() -> (
        DataDirectory,
        DataDirectory,
        (StorageThreads, StorageThreads),
    ) {
        let mem_profiler_chan = profile_mem::Profiler::create();
        let data_directory = DataDirectory::temporary_with_fallback(None);
        let private_data_directory = DataDirectory::temporary_with_fallback(None);
        let threads = storage::new_storage_threads(
            mem_profiler_chan,
            &data_directory,
            &private_data_directory,
        );
        (data_directory, private_data_directory, threads)
    }

    pub(crate) fn new() -> Self {
        let (data_directory, private_data_directory, threads) = Self::create_threads();
        Self {
            data_directory: Some(data_directory),
            private_data_directory: Some(private_data_directory),
            threads: threads.1,
            private: false,
        }
    }

    fn new_private() -> Self {
        let (data_directory, private_data_directory, threads) = Self::create_threads();
        Self {
            data_directory: Some(data_directory),
            private_data_directory: Some(private_data_directory),
            threads: threads.0,
            private: true,
        }
    }

    pub(crate) fn restart(mut self) -> Self {
        let data_directory = self.data_directory.take().unwrap();
        let private_data_directory = self.private_data_directory.take().unwrap();
        let mem_profiler_chan = profile_mem::Profiler::create();
        let threads = storage::new_storage_threads(
            mem_profiler_chan,
            &data_directory,
            &private_data_directory,
        );

        Self {
            data_directory: Some(data_directory),
            private_data_directory: Some(private_data_directory),
            threads: if self.private { threads.0 } else { threads.1 },
            private: self.private,
        }
    }

    pub(crate) fn threads(&self) -> StorageThreads {
        self.threads.clone()
    }

    pub(crate) fn length(&self, storage_type: WebStorageType, origin: &ImmutableOrigin) -> usize {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::Length(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                origin.clone(),
            ))
            .unwrap();
        receiver.recv().unwrap()
    }

    pub(crate) fn key(
        &self,
        storage_type: WebStorageType,
        origin: &ImmutableOrigin,
        index: u32,
    ) -> Option<String> {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::Key(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                origin.clone(),
                index,
            ))
            .unwrap();
        receiver.recv().unwrap()
    }

    pub(crate) fn keys(
        &self,
        storage_type: WebStorageType,
        origin: &ImmutableOrigin,
    ) -> Vec<String> {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::Keys(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                origin.clone(),
            ))
            .unwrap();
        receiver.recv().unwrap()
    }

    pub(crate) fn get_item(
        &self,
        storage_type: WebStorageType,
        origin: &ImmutableOrigin,
        key: &str,
    ) -> Option<String> {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::GetItem(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                origin.clone(),
                key.into(),
            ))
            .unwrap();
        receiver.recv().unwrap()
    }

    pub(crate) fn set_item(
        &self,
        storage_type: WebStorageType,
        origin: &ImmutableOrigin,
        key: &str,
        value: &str,
    ) -> Result<(bool, Option<String>), ()> {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::SetItem(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                origin.clone(),
                key.into(),
                value.into(),
            ))
            .unwrap();
        receiver.recv().unwrap()
    }

    pub(crate) fn remove_item(
        &self,
        storage_type: WebStorageType,
        origin: &ImmutableOrigin,
        key: &str,
    ) -> Option<String> {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::RemoveItem(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                origin.clone(),
                key.into(),
            ))
            .unwrap();
        receiver.recv().unwrap()
    }

    pub(crate) fn clear(&self, storage_type: WebStorageType, origin: &ImmutableOrigin) -> bool {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::Clear(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                origin.clone(),
            ))
            .unwrap();
        receiver.recv().unwrap()
    }

    /// Gracefully shut down the webstorage thread to avoid dangling threads in tests.
    fn shutdown(&self) {
        let (sender, receiver) = base_channel::channel().unwrap();
        self.threads
            .send(WebStorageThreadMsg::Exit(sender))
            .expect("failed to send Exit");
        // Wait for acknowledgement so the thread terminates before the test ends.
        let _ = receiver.recv();
    }
}

impl Drop for WebStorageTest {
    fn drop(&mut self) {
        self.shutdown();
    }
}

#[test]
fn set_and_get_item() {
    let test = WebStorageTest::new();
    let url = ServoUrl::parse("https://example.com").unwrap();

    // Set a value.
    let result = test.set_item(WebStorageType::Local, &url.origin(), "foo", "bar");
    assert_eq!(result, Ok((true, None)));

    // Retrieve the value.
    let result = test.get_item(WebStorageType::Local, &url.origin(), "foo");
    assert_eq!(result, Some("bar".into()));
}

#[test]
fn set_and_get_item_in_private() {
    let test = WebStorageTest::new_private();
    let url = ServoUrl::parse("https://example.com").unwrap();

    // Set a value.
    let result = test.set_item(WebStorageType::Local, &url.origin(), "foo", "bar");
    assert_eq!(result, Ok((true, None)));

    // Retrieve the value.
    let result = test.get_item(WebStorageType::Local, &url.origin(), "foo");
    assert_eq!(result, Some("bar".into()));
}

#[test]
fn length_key_and_keys() {
    let test = WebStorageTest::new();
    let url = ServoUrl::parse("https://example.com").unwrap();

    // Insert two items.
    for (k, v) in [("foo", "v1"), ("bar", "v2")] {
        let _ = test.set_item(WebStorageType::Local, &url.origin(), k, v);
    }

    // Verify length.
    let result = test.length(WebStorageType::Local, &url.origin());
    assert_eq!(result, 2);

    // Verify key(0) returns one of the inserted keys.
    let result = test.key(WebStorageType::Local, &url.origin(), 0);
    let key0 = result.unwrap();
    assert!(key0 == "foo" || key0 == "bar");

    // Verify keys vector contains both keys.
    let result = test.keys(WebStorageType::Local, &url.origin());
    assert_eq!(result.len(), 2);
    assert!(result.contains(&"foo".to_string()));
    assert!(result.contains(&"bar".to_string()));
}

#[test]
fn remove_item_and_clear() {
    let test = WebStorageTest::new();
    let url = ServoUrl::parse("https://example.com").unwrap();

    // Insert items.
    for (k, v) in [("foo", "v1"), ("bar", "v2")] {
        let _ = test.set_item(WebStorageType::Local, &url.origin(), k, v);
    }

    // Remove one item and verify old value is returned.
    let result = test.remove_item(WebStorageType::Local, &url.origin(), "foo");
    assert_eq!(result, Some("v1".into()));

    // Removing again should return None.
    let result = test.remove_item(WebStorageType::Local, &url.origin(), "foo");
    assert_eq!(result, None);

    // Clear storage and verify it reported change.
    let result = test.clear(WebStorageType::Local, &url.origin());
    assert!(result);

    // Length should now be zero.
    let result = test.length(WebStorageType::Local, &url.origin());
    assert_eq!(result, 0);
}

fn test_origin_descriptors(
    test: WebStorageTest,
    storage_type: WebStorageType,
    survives_restart: bool,
) {
    let threads = test.threads();
    let url = ServoUrl::parse("https://example.com").unwrap();

    // Set a value.
    let _ = test.set_item(storage_type, &url.origin(), "foo", "bar");

    // Verify descriptors.
    let descriptors = threads.webstorage_origins(storage_type);
    assert_eq!(descriptors.len(), 1);
    assert_eq!(descriptors[0].name, "https://example.com");

    // Restart storage threads.
    let test = test.restart();
    let threads = test.threads();

    // There should still be descriptors.
    let descriptors = threads.webstorage_origins(storage_type);
    if survives_restart {
        assert_eq!(descriptors.len(), 1);
        assert_eq!(descriptors[0].name, "https://example.com");
    } else {
        assert!(descriptors.is_empty());
    }
}

#[test]
fn origin_descriptors_session() {
    let test = WebStorageTest::new();
    test_origin_descriptors(
        test,
        WebStorageType::Session,
        /* survives_restart */ false,
    );
}

#[test]
fn origin_descriptors_local() {
    let test = WebStorageTest::new();
    test_origin_descriptors(
        test,
        WebStorageType::Local,
        /* survives_restart */ true,
    );
}

fn test_clear_data_for_sites(test: WebStorageTest, storage_type: WebStorageType) {
    let threads = test.threads();
    let url = ServoUrl::parse("https://example.com").unwrap();

    // Set a value.
    let _ = test.set_item(storage_type, &url.origin(), "foo", "bar");

    // Verify length.
    let result = test.length(storage_type, &url.origin());
    assert_eq!(result, 1);

    // Verify descriptors.
    let descriptors = threads.webstorage_origins(storage_type);
    assert_eq!(descriptors.len(), 1);

    // Clear site.
    threads.clear_webstorage_for_sites(storage_type, &["example.com"]);

    // Length should now be zero.
    let result = test.length(storage_type, &url.origin());
    assert_eq!(result, 0);

    // There should now be no descriptors.
    let descriptors = threads.webstorage_origins(storage_type);
    match storage_type {
        WebStorageType::Session => assert_eq!(descriptors.len(), 0),
        WebStorageType::Local =>
        // TODO: Fix localStorage to not create origin descriptors for
        // read only operations (the length check above).
        {
            assert_eq!(descriptors.len(), 1)
        },
    }

    // Restart storage threads.
    let test = test.restart();
    let threads = test.threads();

    // Length should still be zero.
    let result = test.length(storage_type, &url.origin());
    assert_eq!(result, 0);

    // There should still be no descriptors.
    let descriptors = threads.webstorage_origins(storage_type);
    match storage_type {
        WebStorageType::Session => assert_eq!(descriptors.len(), 0),
        WebStorageType::Local =>
        // TODO: Fix localStorage to not create origin descriptors for
        // read only operations (the length check above).
        {
            assert_eq!(descriptors.len(), 1)
        },
    }

    // Set a different value.
    let _ = test.set_item(storage_type, &url.origin(), "foo2", "bar2");

    // Verify the original value doesn't exist.
    let result = test.get_item(storage_type, &url.origin(), "foo");
    assert_eq!(result, None);
}

#[test]
fn clear_data_for_sites_session() {
    let test = WebStorageTest::new();
    test_clear_data_for_sites(test, WebStorageType::Session);
}

#[test]
fn clear_data_for_sites_local() {
    let test = WebStorageTest::new();
    test_clear_data_for_sites(test, WebStorageType::Local);
}

#[test]
fn clear_data_for_sites_local_private() {
    let test = WebStorageTest::new_private();
    test_clear_data_for_sites(test, WebStorageType::Local);
}

#[test]
fn no_storage_type_conflict() {
    // Ensures that editing session storage does not affect local storage and vice versa.
    let mut test = WebStorageTest::new();
    let url = ServoUrl::parse("https://example.com").unwrap();
    test.set_item(
        WebStorageType::Local,
        &url.origin(),
        "key".into(),
        "local_value".into(),
    )
    .unwrap();
    // Set session storage item.
    test.set_item(
        WebStorageType::Session,
        &url.origin(),
        "key".into(),
        "session_value".into(),
    )
    .unwrap();
    // Shutdown threads to ensure data is cleared from session storage and local storage is loaded from disk
    test = test.restart();
    let result = test.get_item(WebStorageType::Local, &url.origin(), "key".into());
    assert_eq!(result, Some("local_value".into()));
    // Get session storage item.
    let result = test.get_item(WebStorageType::Session, &url.origin(), "key".into());
    assert_eq!(result, None);
}

/// A grant for `scope`, made as in the constellation: for a frame of site `site` in a page of
/// site `top`.
fn issue(
    scope: ScriptEventLoopId,
    top: Option<Host>,
    site: Option<Host>,
) -> WebviewGrant<ScriptEventLoopId, WebViewId, Host> {
    let mut ledger = GrantLedger::<_, u8, u8, WebViewId, (), _>::new(false);
    let event_loop = ScriptEventLoopId::new();
    ledger.add_loop(event_loop, 0, false).unwrap();
    let page = DocumentPlan::load(None, false, false, None, top);
    let page_scope = ScriptEventLoopId::new();
    ledger
        .open(event_loop, 0, (TEST_WEBVIEW_ID, ()), page_scope, page)
        .unwrap();
    let frame = DocumentPlan::load(Some(0), false, false, None, site);
    let grant = ledger.open(event_loop, 1, (TEST_WEBVIEW_ID, ()), scope, frame);
    grant.unwrap().webview_grants().remove(0)
}

/// A script event loop's channel reaches only its own site, even with a forged origin.
#[test]
fn scoped_channel_rejects_other_sites() {
    let (_data, _private_data, (_, threads)) = WebStorageTest::create_threads();
    let site_of = |url: &str| registered_domain_name(&ServoUrl::parse(url).unwrap());
    let a = ServoUrl::parse("https://a.com").unwrap().origin();
    let issue = |url| {
        let site = site_of(url);
        issue(ScriptEventLoopId::new(), site.clone(), site)
    };
    let granted = |url| {
        let grant = issue(url);
        let scope = grant.clone().into_parts().0;
        threads.granted(&scope, vec![grant])
    };
    let (scoped_a, scoped_b) = (granted("https://a.com"), granted("https://b.com"));
    let get = |threads: &StorageThreads| {
        let (sender, receiver) = base_channel::channel().unwrap();
        let msg = WebStorageThreadMsg::GetItem(
            sender,
            WebStorageType::Local,
            TEST_WEBVIEW_ID,
            a.clone(),
            "k".into(),
        );
        threads.send(msg).unwrap();
        receiver.recv().ok()
    };
    let (sender, receiver) = base_channel::channel().unwrap();
    let msg = WebStorageThreadMsg::SetItem(
        sender,
        WebStorageType::Local,
        TEST_WEBVIEW_ID,
        a.clone(),
        "k".into(),
        "v".into(),
    );
    scoped_a.send(msg).unwrap();
    assert!(receiver.recv().unwrap().is_ok());
    assert_eq!(get(&scoped_a), Some(Some("v".into())));
    assert_eq!(get(&scoped_b), None, "b.com's loop read a.com's storage");
    assert_eq!(
        get(&threads.scoped_to(issue("https://a.com").into_parts().0)),
        None,
        "a loop got access without a grant for web storage"
    );
}

/// An a.com iframe under b.com and under c.com, and an a.com tab: three partitions for the
/// same origin (localStorage and sessionStorage). The top-level site comes from the grant
/// of the pipeline's scope only. Two a.com frames under b.com share. Data written by the
/// a.com tab is still on the unscoped (first-party) key, as before partitioning.
#[test]
fn iframe_in_two_top_level_sites_is_partitioned() {
    let (_data, _private_data, (_, threads)) = WebStorageTest::create_threads();
    let site_of = |url: &str| registered_domain_name(&ServoUrl::parse(url).unwrap());
    let a = ServoUrl::parse("https://a.com").unwrap().origin();
    let scope = |top: &str, frame: &str| {
        let grant = issue(ScriptEventLoopId::new(), site_of(top), site_of(frame));
        let scope = grant.clone().into_parts().0;
        threads.granted(&scope, vec![grant])
    };
    let tab_a = scope("https://a.com", "https://a.com");
    let a_in_b = scope("https://b.com", "https://a.com");
    let a_in_b2 = scope("https://www.b.com", "https://sub.a.com");
    let a_in_c = scope("https://c.com", "https://a.com");
    let a_in_sandboxed_top = scope("about:blank", "https://a.com");
    for storage_type in [WebStorageType::Local, WebStorageType::Session] {
        let set = |threads: &StorageThreads, value: &str| {
            let (sender, receiver) = base_channel::channel().unwrap();
            let msg = WebStorageThreadMsg::SetItem(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                a.clone(),
                "k".into(),
                value.into(),
            );
            threads.send(msg).unwrap();
            receiver.recv().ok()
        };
        let get = |threads: &StorageThreads| {
            let (sender, receiver) = base_channel::channel().unwrap();
            let msg = WebStorageThreadMsg::GetItem(
                sender,
                storage_type,
                TEST_WEBVIEW_ID,
                a.clone(),
                "k".into(),
            );
            threads.send(msg).unwrap();
            receiver.recv().ok()
        };
        assert!(set(&tab_a, "tab").unwrap().is_ok());
        assert!(set(&a_in_b, "in b").unwrap().is_ok());
        assert_eq!(get(&tab_a), Some(Some("tab".into())), "{storage_type:?}");
        assert_eq!(get(&a_in_b), Some(Some("in b".into())), "{storage_type:?}");
        assert_eq!(
            get(&a_in_b2),
            Some(Some("in b".into())),
            "same (top, frame) sites share"
        );
        assert_eq!(
            get(&a_in_c),
            Some(None),
            "a.com under c.com saw another partition"
        );
        assert!(set(&a_in_c, "in c").unwrap().is_ok());
        assert_eq!(get(&a_in_b), Some(Some("in b".into())));
        assert_eq!(get(&tab_a), Some(Some("tab".into())));
        assert_eq!(
            get(&a_in_sandboxed_top),
            None,
            "opaque top-level site got data access"
        );
        // The unscoped (trusted) sender uses the first-party key.
        assert_eq!(get(&threads), Some(Some("tab".into())));
    }
}

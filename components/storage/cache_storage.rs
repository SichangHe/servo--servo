/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

use std::collections::HashMap;
use std::fmt::Debug;
use std::thread;

use indexmap::IndexMap;
use log::error;
use net_traits::request::Request;
use net_traits::response::Response;
use servo_base::generic_channel::{self, GenericReceiver};
use servo_url::ImmutableOrigin;
use storage_traits::cache_storage::{
    CacheStorageError, CacheStorageThreadHandle, CacheStorageThreadMessage,
    CacheStorageThreadResponse,
};
use storage_traits::client_storage::{
    ClientStorageThreadHandle, StorageIdentifier, StorageProxyMap, StorageType,
};

use crate::partition::admit_cache_storage;

/// Whose caches: the top-level part of the partition (see [`storage_traits::StorageScope`]), and
/// the origin.
type StorageKey = (Option<String>, ImmutableOrigin);

trait CacheStorageEngine {
    type Error: Debug;

    /// <https://w3c.github.io/ServiceWorker/#cache-storage-has>
    fn has_cache(
        &self,
        key: &StorageKey,
        cache_name: &str,
    ) -> Result<bool, CacheStorageError<Self::Error>>;

    /// <https://w3c.github.io/ServiceWorker/#cache-storage-open>
    fn open_cache(
        &mut self,
        key: StorageKey,
        cache_name: String,
        proxy_map: &StorageProxyMap,
    ) -> Result<(), CacheStorageError<Self::Error>>;

    /// <https://w3c.github.io/ServiceWorker/#cache-keys>
    fn keys(
        &mut self,
        key: StorageKey,
        cache_name: &str,
    ) -> Result<Vec<String>, CacheStorageError<Self::Error>>;

    /// <https://w3c.github.io/ServiceWorker/#cache-storage-keys>
    fn cache_names(&self, key: &StorageKey) -> Vec<String>;

    /// <https://w3c.github.io/ServiceWorker/#dom-cachestorage-delete>
    fn delete_cache(
        &mut self,
        key: StorageKey,
        cache_name: &str,
        proxy_map: &StorageProxyMap,
    ) -> Result<bool, CacheStorageError<Self::Error>>;
}

/// <https://w3c.github.io/ServiceWorker/#dfn-request-response-list>
pub struct RequestResponseList {
    /// A list of tuples consisting of a request (a request) and a response (a response)
    pub list: Vec<(Request, Response)>,
}

pub struct MemCacheStorageEngine {
    /// “A name to cache map is an ordered map”
    /// <https://w3c.github.io/ServiceWorker/#dfn-name-to-cache-map>
    caches_by_key: HashMap<StorageKey, IndexMap<String, RequestResponseList>>,
}

impl CacheStorageEngine for MemCacheStorageEngine {
    type Error = ();

    /// <https://w3c.github.io/ServiceWorker/#cache-storage-has>
    /// The parallel steps.
    fn has_cache(
        &self,
        key: &StorageKey,
        cache_name: &str,
    ) -> Result<bool, CacheStorageError<Self::Error>> {
        // Step 2.1:For each key → value of the relevant name to cache map:
        // Step 2.1.1: If cacheName matches key, resolve promise with true and abort these steps.
        // Step 2.2: Resolve promise with false.
        // Note: promise resolved in the callback in CacheStorage.
        Ok(self
            .caches_by_key
            .get(key)
            .is_some_and(|caches| caches.contains_key(cache_name)))
    }

    /// <https://w3c.github.io/ServiceWorker/#cache-storage-open>
    /// The parallel steps.
    fn open_cache(
        &mut self,
        key: StorageKey,
        cache_name: String,
        proxy_map: &StorageProxyMap,
    ) -> Result<(), CacheStorageError<Self::Error>> {
        // Step 2.1: For each key → value of the relevant name to cache map:
        // Step 2.1.1: If cacheName matches key, then:
        // Resolve promise with a new Cache object that represents value.
        // Note: promise resolved in script.
        if self.has_cache(&key, &cache_name)? {
            // Step 2.1.2: Abort these steps.
            return Ok(());
        }

        // Step 2.2: Let cache be a new request response list.
        let cache = RequestResponseList { list: Vec::new() };

        // Step 2.3: Set the relevant name to cache map[cacheName] to cache.
        // If this cache write operation failed due to exceeding the granted quota limit,
        // reject promise with a QuotaExceededError and abort these steps.
        // Note: there are no quota checks storage side at this point.
        let Ok(response) = proxy_map
            .handle
            .create_database(proxy_map.bottle_id, cache_name.clone())
            .recv()
        else {
            return Err(CacheStorageError::Internal(()));
        };
        if response.is_err() {
            return Err(CacheStorageError::Internal(()));
        }
        self.caches_by_key
            .entry(key)
            .or_default()
            .insert(cache_name, cache);

        // Step 2.4: Resolve promise with a new Cache object that represents cache.
        // Note: promise resolved in script.
        Ok(())
    }

    /// <https://w3c.github.io/ServiceWorker/#cache-keys>
    /// The parallel steps.
    fn keys(
        &mut self,
        key: StorageKey,
        cache_name: &str,
    ) -> Result<Vec<String>, CacheStorageError<Self::Error>> {
        // Step 5.1: Let requests be an empty list.
        let mut requests: Vec<String> = Vec::new();

        // Step 5.2: If the optional argument request is omitted, then:
        // Step 5.2.1: For each requestResponse of the relevant request response list:
        let Some(relevant_cache) = self
            .caches_by_key
            .get(&key)
            .and_then(|caches| caches.get(cache_name))
        else {
            return Err(CacheStorageError::Internal(()));
        };
        // Step 5.2.2: Add requestResponse’s request to requests.
        for (request, _response) in &relevant_cache.list {
            requests.push(request.url().to_string());
        }

        // Step 5.3: Else:
        // Note: implementing this steps depends on Query Cache; todo.

        Ok(requests)
    }

    fn cache_names(&self, key: &StorageKey) -> Vec<String> {
        // Step 2.1: Let cacheKeys be the result of getting the keys of the relevant name to cache map.
        // Note: The items in the result ordered set are in the order that their corresponding entry
        // was added to the name to cache map.
        self.caches_by_key
            .get(key)
            .map(|caches| caches.keys().cloned().collect())
            .unwrap_or_default()
    }

    /// <https://w3c.github.io/ServiceWorker/#dom-cachestorage-delete>
    /// The "running the algorithm specified in has" part, and the parallel steps.
    fn delete_cache(
        &mut self,
        key: StorageKey,
        cache_name: &str,
        proxy: &StorageProxyMap,
    ) -> Result<bool, CacheStorageError<Self::Error>> {
        // Step 1: Let promise be the result of running the algorithm specified in has(cacheName) method with cacheName.
        // Step 2: Return the result of reacting to promise with a fulfillment handler that,
        // when called with argument cacheExists,
        // performs the following substeps:
        // Note: skipping th promise here.

        // Step 2.1: If cacheExists is false, then:
        // Step 2.1.1: Return false.
        let Some(caches) = self.caches_by_key.get_mut(&key) else {
            return Ok(false);
        };

        // Step 2.3: Run the following substeps in parallel:
        // Step 2.3.1: Remove the relevant name to cache map[cacheName].
        let has = caches.shift_remove(cache_name).is_some();
        if caches.is_empty() {
            self.caches_by_key.remove(&key);
        }

        if has {
            let Ok(response) = proxy
                .handle
                .delete_database(proxy.bottle_id, cache_name.to_string())
                .recv()
            else {
                return Err(CacheStorageError::Internal(()));
            };
            if response.is_err() {
                return Err(CacheStorageError::Internal(()));
            }
        }

        // Step 2.3.2: Resolve cacheJobPromise with true.
        // Note: promise resolved in script.
        Ok(has)
    }
}

pub trait CacheStorageThreadFactory {
    /// `client_storage` is the unscoped handle.
    fn new(client_storage: ClientStorageThreadHandle) -> Self;
}

impl CacheStorageThreadFactory for CacheStorageThreadHandle {
    // Current memory-only implementation needs no tempdir or config dir.
    fn new(client_storage: ClientStorageThreadHandle) -> CacheStorageThreadHandle {
        let (generic_sender, generic_receiver) = generic_channel::channel().unwrap();
        thread::Builder::new()
            .name("CacheStorageThread".to_owned())
            .spawn(move || {
                let engine = MemCacheStorageEngine {
                    caches_by_key: Default::default(),
                };
                let mut cache_storage_thread =
                    CacheStorageThread::new(client_storage, generic_receiver, engine);
                cache_storage_thread.start();
            })
            .expect("Thread spawning failed");

        CacheStorageThreadHandle::new(generic_sender)
    }
}

struct CacheStorageThread<E: CacheStorageEngine> {
    receiver: GenericReceiver<CacheStorageThreadMessage>,
    client_storage: ClientStorageThreadHandle,
    engine: E,
}

impl<E> CacheStorageThread<E>
where
    E: CacheStorageEngine,
{
    pub fn new(
        client_storage: ClientStorageThreadHandle,
        receiver: GenericReceiver<CacheStorageThreadMessage>,
        engine: E,
    ) -> CacheStorageThread<E> {
        CacheStorageThread {
            client_storage,
            receiver,
            engine,
        }
    }

    /// <https://w3c.github.io/ServiceWorker/#relevant-name-to-cache-map>
    fn relevant_name_to_cache_map(
        &self,
        key: &StorageKey,
    ) -> Result<StorageProxyMap, CacheStorageError<E::Error>> {
        self.client_storage
            .obtain_a_partitioned_storage_bottle_map(
                StorageType::Local,
                None,
                StorageIdentifier::Caches,
                key.0.clone(),
                key.1.clone(),
            )
            .recv()
            .map_err(|error| error.to_string())
            .flatten()
            .map_err(CacheStorageError::ClientStorage)
    }

    pub fn start(&mut self) {
        while let Ok(message) = self.receiver.recv() {
            // The top-level part of the partition, for a message from a script.
            let (message, top) = match message {
                CacheStorageThreadMessage::FromScript(scope, message) => {
                    let Some(top) = admit_cache_storage(&scope, &message) else {
                        continue;
                    };
                    (*message, top)
                },
                message => (message, None),
            };
            match message {
                CacheStorageThreadMessage::HasCache {
                    cache_name,
                    callback,
                    origin,
                } => {
                    let result = self.engine.has_cache(&(top, origin), &cache_name);
                    if callback
                        .send(CacheStorageThreadResponse::HasCacheResult(
                            result.map_err(|e| format!("{:?}", e)),
                        ))
                        .is_err()
                    {
                        error!("Failed to send response to script for HasCache message.");
                    }
                },
                CacheStorageThreadMessage::OpenCache {
                    cache_name,
                    callback,
                    origin,
                } => {
                    let key = (top, origin);
                    let result = self
                        .relevant_name_to_cache_map(&key)
                        .and_then(|proxy| self.engine.open_cache(key, cache_name.clone(), &proxy));
                    if callback
                        .send(CacheStorageThreadResponse::OpenCacheResult {
                            result: result.map_err(|e| format!("{:?}", e)),
                            cache_name,
                        })
                        .is_err()
                    {
                        error!("Failed to send response to script for OpenCache message.");
                    }
                },
                CacheStorageThreadMessage::Keys {
                    cache_name,
                    callback,
                    origin,
                } => {
                    let result = self.engine.keys((top, origin), &cache_name);
                    if callback
                        .send(CacheStorageThreadResponse::KeysResult(
                            result.map_err(|e| format!("{:?}", e)),
                        ))
                        .is_err()
                    {
                        error!("Failed to send response to script for Keys message.");
                    }
                },
                CacheStorageThreadMessage::CacheNames { origin, callback } => {
                    let names = self.engine.cache_names(&(top, origin));
                    if callback
                        .send(CacheStorageThreadResponse::CacheNames(names))
                        .is_err()
                    {
                        error!("Failed to send response to script for CacheNames message.");
                    }
                },
                CacheStorageThreadMessage::DeleteCache {
                    cache_name,
                    callback,
                    origin,
                } => {
                    let key = (top, origin);
                    let result = self
                        .relevant_name_to_cache_map(&key)
                        .and_then(|proxy| self.engine.delete_cache(key, &cache_name, &proxy));
                    if callback
                        .send(CacheStorageThreadResponse::DeleteCacheResult(
                            result.map_err(|e| format!("{:?}", e)),
                        ))
                        .is_err()
                    {
                        error!("Failed to send response to script for DeleteCache message.");
                    }
                },
                CacheStorageThreadMessage::Exit(sender) => {
                    let _ = sender.send(());
                    break;
                },
                CacheStorageThreadMessage::FromScript(..) => {
                    error!("Unexpected nested cache storage message");
                },
            }
        }
    }
}

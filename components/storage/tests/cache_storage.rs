/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

use servo_base::generic_channel;
use storage::{CacheStorageThreadFactory, ClientStorageThreadFactory, DataDirectory};
use storage_traits::cache_storage::{CacheStorageThreadHandle, CacheStorageThreadMessage};
use storage_traits::client_storage::ClientStorageThreadHandle;

#[test]
fn test_exit() {
    let directory = DataDirectory::temporary_with_fallback(None);
    let client_storage: ClientStorageThreadHandle = ClientStorageThreadFactory::new(&directory);
    let handle: CacheStorageThreadHandle = CacheStorageThreadFactory::new(client_storage);
    let (sender, receiver) = generic_channel::channel().unwrap();
    handle
        .send(CacheStorageThreadMessage::Exit(sender.into()))
        .unwrap();
    receiver.recv().unwrap();

    // Workaround for https://github.com/servo/servo/issues/32912
    #[cfg(windows)]
    std::thread::sleep(std::time::Duration::from_millis(1000));
}

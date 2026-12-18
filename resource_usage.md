# Resource usage for the isolation experiments
(authored by agents unless marked 🧑)

Static check on 2026-12-18 at c15869a262a3db1d9bfff1782ae53f07f869b0b2.
The check includes local changes to networking and WebStorage and the
untracked partition implementation, partition tests and shared isolation_core
crate. Checking out the commit alone will omit these changes.

Cargo checks and tests can compile dependencies in parallel. Code generation
and linking can use substantial CPU and RAM. Cargo writes dependencies,
intermediate files and test binaries to disk. The local Cargo.toml adds
`path = "components/shared/isolation_core"`. Check that crate is present
before building. Prefer one build job and one test thread, with a bounded
target directory. Filter servo-net tests to `partition::` to limit runtime.
This still builds the test binary.

The local components/net/tests/partition.rs uses `TempDir::new()`.
In components/net/partition.rs each persistent site can add a
`cookie_jar_site_{stem}.json` file and a cache directory under
`partitions`. The resource thread can schedule multiple
`partition.http_cache.drain_to_disk().await` operations together.
Site count and cached response sizes therefore affect memory, disk use
and bursts of writes. In components/storage/webstorage/mod.rs, storage
also reads and writes `localstorage.json` and opens SQLite engines via
`SqliteEngine::new`. Use a disposable profile and limit temporary storage.

No runs or peak measurements. CPU, RAM and I/O limits for the whole
process tree still need to be set before use. Dependency build scripts,
the full test suite and browser workloads remain unchecked.

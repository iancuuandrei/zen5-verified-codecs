# Zen 5 codec measurements and referee

Run the commands below from `/mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench` in Ubuntu WSL2. All generated files, build trees, archives, fixtures and scratch files stay under this directory. The supplied binaries target this Ryzen 9 9955HX. The referee uses AVX-512BW for byte comparisons and OpenSSL for SHA-256 and signatures. The measured misa77 implementation dispatches to upstream AVX2 assembly, with portable and SSE2 paths kept at upstream baseline flags.

## Reading the results

The [interactive comparison](baselines.html) switches between corpora. The [execution record](EXECUTION.md) includes scheduler and referee counts. [BASELINES.md](BASELINES.md) shows the separate Silesia and holdout tables. [baselines_zen5.json](baselines_zen5.json) contains every sample, per-file summaries, hashes, compiler and affinity details. File sizes are exact integers. For a corpus ratio, divide the sum of input sizes by the sum of compressed sizes. For a throughput sample, divide the same input total by summed wall time for one pass, using 1 MB = 1,000,000 bytes.

The primary measurements use the one-shot in-memory APIs via [references.cpp](referee/references.cpp). Each file starts a separate stream. LZ4 level 1 uses the default block encoder and level 9 uses HC. Both require the original size out of band. The LZ4 CLI uses a different, framed representation. No tar headers or cross-file dictionaries are charged or exploited. zstd emits standard frames. misa77 emits its native stream.

`taskset -c 0` pins the Python process to one WSL logical CPU, with one OS thread checked after each file. The code allocates and touches reusable buffers, warms each codec and level on a 256 KiB prefix, then runs three independently shuffled rounds. Every encode gets a complete untimed decode followed by five timed decodes with a different output fill on each call. Every decode is checked by SHA-256 and exact bytes. Repeated encodes must yield the same compressed hash. The observations include all three encode samples and all fifteen decode samples per file and level. The clock includes the library call and ctypes boundary. It excludes file reads, Python verification, memory prefaulting and SHA-256. No sample filtering or speed correction is used.

The delivered run resumed during round three. The first process ended after 488 fully journaled observations. The continuation verified the code, CPU, all three binaries, corpus hashes and exact shuffled order, then recorded the remaining 139 observations on logical CPU 0. A fresh 256 KiB prefix warmed each remaining codec-level pair. The elapsed gap did not enter any codec timer. The [original journal](evidence/baselines.progress.jsonl) and the [continuation](evidence/continuation-001.jsonl) are preserved. The verifier checks the combined observations against those journals and replays the seeded schedule.

WSL affinity cannot reserve a physical host core or control frequency, thermal throttling or host scheduling. Other work was active, especially in the first round. The supplied measurements are wall-clock observations under that load. The signed referee uses logical CPU 20 for its separate validation run while CPU 0 is busy. Its timings include a parent/child synchronization exchange for library calls or process start and I/O for CLI calls. Compare like execution modes and CPU conditions.

## Verify the delivered results

```bash
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" PYTHONDONTWRITEBYTECODE=1
python3 verify.py
# For substitution resistance supply the digest retained outside this directory.
python3 verify.py --expected-seal "$TRUSTED_BENCH_SHA256"
```

`verify.py` checks the manifests, signed reports, exact matrix coverage, bitstream and source hashes, pass timings, percentiles and all reported ratios. It re-renders the Markdown for comparison. [sources_verified.json](sources_verified.json) records an independent Silesia mirror comparison and 11 CLI smoke tests. `BENCH.sha256` binds the delivered code, binaries, corpus hashes, results, public keys and signatures. Save its digest separately. A checksum stored beside writable artifacts alone cannot prove who produced them.

## Rebuild or rerun

Use a fresh benchmark directory for a new run to preserve the original measurements and signatures. The build downloads pinned source revisions if absent. It refuses to reset an existing checkout. Existing sealed data must exactly match a regenerated corpus. A clean rebuild needs GCC/G++, CMake, GNU make 4.4+, OpenSSL 3 development files, git, curl, util-linux and Python 3.11+. The original toolchain was Ubuntu 26.04.1, GCC 15.2, CMake 4.2.3, GNU make 4.4.1, Python 3.14.4 and OpenSSL 3.5.5.

```bash
mkdir -p tmp
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" PYTHONDONTWRITEBYTECODE=1
bash build.sh
ctest --test-dir third_party/misa77/build --output-on-failure
python3 verify_sources.py
python3 referee/test_referee.py
taskset -c 0 python3 run_baselines.py
bash referee/run_checks.sh referee/reports 0
python3 verify.py
python3 chart.py
python3 execution_note.py
python3 seal_results.py
```

`run_baselines.py` overwrites the result JSON and Markdown upon completion. It emits a line-buffered journal in `tmp/baselines.progress.jsonl`. A partial journal is never a completed result. If the original process has stopped without completing, run `taskset -c 0 python3 resume_baselines.py` from the same directory. Preserve the journal and every `tmp/continuation-*.jsonl` file under `evidence/` for verification. The referee requires fresh output names. A rebuild with a different compiler may change hashes, which requires a new run and independent seal. Avoid benchmarking while compiling or running another benchmark for the cleanest timing.

## Provenance and sealing

| Component | Revision or SHA-256 |
|---|---|
| [misa77 0.9.0](https://github.com/welcome-to-the-sunny-side/misa77/tree/8abad1d7ef6ba3a2ebac0277654f512f3334e017) | `8abad1d7ef6ba3a2ebac0277654f512f3334e017` |
| [zstd v1.6.0](https://github.com/facebook/zstd/tree/v1.6.0) | `916e8e70b33317d469a41ee837e47317807815c8` |
| [lz4 v1.12.0](https://github.com/lz4/lz4/tree/v1.12.0) | `36f36d0f3e59668936da3d2b3a48e85cd1613062` |
| [Official Silesia ZIP](https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip) | `0626e25f45c0ffb5dc801f13b7c82a3b75743ba07e3a71835a41e3d9f63c77af` |
| [Independent ZIP mirror](https://github.com/MiloszKrajewski/SilesiaCorpus/tree/3f3fa2cdbbb3795c903b74e774acb309e1360337) | `3f3fa2cdbbb3795c903b74e774acb309e1360337` |
| [Silesia manifest](corpora/silesia.sha256), 12 files, 211,938,580 bytes | `e39b22c5b2fb876502e071d8f690dcf7521b7b16d4e0e7ecf6ea0727c44dd635` |
| [Holdout manifest](corpora/holdout_sealed.sha256), 7 files, 42,565,487 bytes | `a5b3ab0ec36e29f84cb4776928080c534c06c835b6e46053b81bc427f6001c20` |
| [Manifest pair](corpora/seals.sha256) | `1df77a00a55dfa5a82b22a55443b8bef0b45b1f1ba57d1a214c6af7dee867ec7` |

The [official Silesia description](https://sun.aei.polsl.pl/~sdeor/index.php?page=silesia) provides the file identities. Local per-file hashes were computed from the official ZIP and cross-checked against the mirror. [prepare_corpora.py](prepare_corpora.py) pins the archives and the exact [GeoJSON revision](https://github.com/datasets/geo-countries/tree/393022911bdf58ce60a6a7869d9012766b6b6d66). The holdout combines that data with [SQLite source](https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip), the [Linux SQLite executable](https://www.sqlite.org/2025/sqlite-tools-linux-x64-3500400.zip) as inert bytes, deterministic events, little-endian records, a raster and an incompressible control. No file overlaps Silesia by hash.

The seal commits to membership and bytes. Anyone with workspace access can inspect the files. For blind evaluation, tune on `--suite silesia` only, freeze the candidate binary hash, then run `--suite holdout_sealed` once under independent custody. Keep the seal outside the optimizer's write access. Reusing the holdout during tuning makes it a validation set.

## Candidate referee

See [referee/README.md](referee/README.md) for the ABI, CLI contract, differential checks, timing, resource limits and signed reports.

# Codec referee

Build and invoke from the parent `bench` directory in WSL. The standalone C++20 executable uses OpenSSL 3, libdl, Linux pidfds, memfd, and AVX-512BW. It takes any single-process adapter that implements [codec.h](codec.h) or the stream CLI contract below. It finds the corpora relative to the installed executable.

```bash
bash referee/build.sh
python3 referee/test_referee.py
referee/referee --lib referee/misa77.so --oracle referee/misa77_portable.so \
    --level 3 --cpu 0 --suite silesia --report tmp/native-3.json
python3 verify.py --report tmp/native-3.json
referee/referee --cli referee/zstd_cli.sh --oracle referee/zstd.so \
    --level 3 --suite smoke --report tmp/cli-3.json
python3 verify.py --report tmp/cli-3.json
```

Use a fresh report filename on each invocation. Existing reports are protected against accidental overwrites. Exit 0 means every requested check passed, 1 means a signed run recorded a failure, and 2 means invocation, setup, integrity or signing failed. A failing run may end early. Only a passing report with the expected inputs should be used for performance.

## Native adapters

Export both functions with C linkage and the exact parameter types in [codec.h](codec.h). Use nonempty whole-file blocks. Return the number of bytes written, or zero to reject. An encoder gets capacity `2 * input_size + 65536`. A decoder gets the true original length as its capacity, even for mutated streams. The output pointer has no extra padding. Inspect [references.cpp](references.cpp) for the three library examples. A new codec can wrap a private library behind those two functions.

```bash
export TMPDIR="$PWD/tmp"
g++ -std=c++20 -O3 -march=native -fPIC -shared -Ireferee path/to/adapter.cpp \
    -o tmp/candidate.so
referee/referee --lib tmp/candidate.so --level 3 --suite silesia \
    --oracle referee/misa77.so --report tmp/check.json
```

Only supply an oracle for a compatible bitstream and level mapping. Both encoders must produce streams the other decoder can read. The oracle also decodes every mutated candidate stream. The referee compares rejection decisions and bytes of all accepted streams. An incompatible or stricter acceptance policy produces a recorded disagreement. For a new format, use a corresponding scalar decoder, or omit `--oracle` to check round trips and crash resistance alone.

## CLI adapters

Use `--cli /path/to/adapter` for the candidate and `--oracle-cli` for a CLI reference. The referee starts the adapter as `adapter encode LEVEL CAPACITY` or `adapter decode LEVEL CAPACITY`. It supplies bytes on standard input, expects only result bytes on standard output and leaves standard error for diagnostics. Exit 0 indicates success and 1 indicates clean rejection. Translate any different codec-specific exit contract in the adapter. Shell wrappers must `exec` the real program without spawning workers. [zstd_cli.sh](zstd_cli.sh) illustrates the required single-thread and synchronous I/O settings for zstd. The SHA-256 field identifies the adapter file. Pin any external executable or dynamic dependencies separately. The delivered bundle also hashes all three reference CLIs.

## Protocol

- `--suite all` runs Silesia and the sealed holdout, reported separately. Other choices are `silesia`, `holdout_sealed`, and `smoke` for a generated non-aligned 131,071-byte fixture. Check input counts and sealed hashes before accepting a run. Recheck file hashes and adapter identities at completion.
- Defaults are `--cpu 0`, `--level 1`, `--passes 5`, `--flips 4`, `--timeout-ms 5000` for each decode and `--encode-timeout-ms 300000` for each encode. Each call runs in a fresh pinned child. The parent detects timeout, abnormal exit, signal, length errors and output prefix writes. The native input is read-only. Trailing guard pages protect both buffers. Resource limits include a 3 GiB address-space cap, no core files and bounded output. The Linux filter disallows process or thread creation and affinity changes.
- A complete untimed decode precedes the measured passes. The parent checks every decode against the original via AVX-512 byte comparison and SHA-256. Native execution measures elapsed time from the parent's start message until the child replies, after loading the library and touching output pages. CLI time covers launch to exit with memory-backed file I/O. The parent computes MB/s from original bytes divided by summed nanoseconds per pass. The primary Python baseline uses a different, direct library boundary.
- Each normal reference file receives four truncations, four deterministic single-bit changes and three all-ones header overwrites at offsets 0, 4 and 8. Additional bit changes are configurable. Generic header overwrites perturb bytes that often hold sizes. They do not guarantee that any specific format parses an oversized size field. For raw LZ4 these are byte perturbations. An unchecked stream can remain valid and decode to different bytes. Reports count these separately from rejections, identical outputs and failures. Finite testing cannot prove safety on all possible inputs.
- The [negative tests](test_referee.py) exercise crash, timeout, invalid length, changed output, prefix corruption, disagreement, modified report and wrong self-hash using a disposable fixture.

## Integrity limits

The build records the executable hash in [referee_sha256.txt](referee_sha256.txt) and source hashes in [source_sha256.txt](source_sha256.txt). Before loading any codec, the referee checks its own executable against the expected hash. Each report includes candidate, optional oracle, binary and corpus digests. After the workers finish, the parent generates a fresh in-memory P-256 key, signs the report with ECDSA and SHA-256, verifies the signature and emits the public key, detached signature and SHA-256 sidecars. It discards the private key. To verify a report independently from its directory, run the following commands with the report filename.

```bash
sha256sum --check misa77-3.json.sha256
openssl dgst -sha256 -verify misa77-3.json.pub.pem -signature misa77-3.json.sig misa77-3.json
```

An ephemeral signature detects changes when an independent party retains the public-key digest or the bundle digest. An actor with write access to every file can replace a report and its signing key together. Protect the external digest. Process isolation here contains accidental failures and measures time outside the codec. It does not sandbox a malicious native binary or prevent a participant from reading a locally accessible holdout. Use independent custody and a disposable isolated machine for untrusted submissions.

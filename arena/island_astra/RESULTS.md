# AS64 on Zen 5 · Astra, generation 1

**AS64 level 3 produced 3.77% fewer bytes on Silesia and 4.11% fewer on the sealed holdout than misa77 level 3.** Median decode was 19.25% faster on Silesia and 29.35% faster on the holdout in the adjacent CPU 0 referee runs. These are single runs. WSL scheduling, clock speed and other activity can change the ranking.

Level 3 cleared 2.4× on Silesia. No level reached the published 5,257.445 MB/s Silesia record. Level 6 delivered the smallest AS64 stream at 2.56839×, short of the 3× goal. Level 6 encoded Silesia at 6.287 MB/s, compared with 32.153 MB/s for level 3.

## Referee measurements

All runs used the Ryzen 9 9955HX under WSL2 Ubuntu, logical CPU 0, one worker at a time, suite `all` and five timed decodes per file. Rates use decimal MB of original data per second. Each decode rate is the median of five aggregate passes. Each ratio includes the entire frame.

The referee signs sizes and decode durations. It omits encode durations. AS64 logged one internal steady-clock measurement per encode before returning to the worker. The unsigned logs match the level, input size, packed size and file order in the signed reports. Encode throughput divides total original bytes by summed encode time. A dash means the reference adapter supplied no timing for that operation. Published encode medians follow in a separate table.

### Silesia · 12 files · 211,938,580 bytes

| Codec and level | Packed bytes | Ratio | Decode MB/s | Encode MB/s |
|:--|--:|--:|--:|--:|
| [**AS64 1**](report_L1.json) | 99,030,059 | 2.14014393× | 2,392.356 | 324.545 |
| [**AS64 3**](report_L3.json) | 86,876,977 | 2.43952526× | 2,744.475 | 32.153 |
| [**AS64 6**](report_L6.json) | 82,517,940 | 2.56839398× | 2,576.678 | 6.287 |
| [misa77-1](reference_misa77_L1.json) | 99,073,179 | 2.13921247× | 2,118.326 | — |
| [misa77-3](reference_misa77_L3.json) | 90,279,080 | 2.34759348× | 2,301.384 | — |
| [misa77-6](reference_misa77_L6.json) | 68,546,286 | 3.09190464× | 1,715.907 | — |
| [zstd-1](reference_zstd_L1.json) | 73,229,468 | 2.89417069× | 559.981 | — |
| [lz4-1](reference_lz4_L1.json) | 100,296,726 | 2.11311564× | 1,531.252 | — |
| [lz4-9](reference_lz4_L9.json) | 77,889,824 | 2.72100474× | 1,902.727 | — |

### Sealed holdout · 7 files · 42,565,487 bytes

| Codec and level | Packed bytes | Ratio | Decode MB/s | Encode MB/s |
|:--|--:|--:|--:|--:|
| [**AS64 1**](report_L1.json) | 26,108,883 | 1.63030670× | 3,741.677 | 660.586 |
| [**AS64 3**](report_L3.json) | 23,339,765 | 1.82373246× | 2,104.003 | 28.613 |
| [**AS64 6**](report_L6.json) | 21,651,690 | 1.96591984× | 1,979.082 | 9.434 |
| [misa77-1](reference_misa77_L1.json) | 25,562,215 | 1.66517209× | 1,549.754 | — |
| [misa77-3](reference_misa77_L3.json) | 24,341,340 | 1.74869120× | 1,626.572 | — |
| [misa77-6](reference_misa77_L6.json) | 19,423,926 | 2.19139462× | 903.251 | — |
| [zstd-1](reference_zstd_L1.json) | 19,773,227 | 2.15268287× | 647.418 | — |
| [lz4-1](reference_lz4_L1.json) | 26,139,539 | 1.62839471× | 1,483.892 | — |
| [lz4-9](reference_lz4_L9.json) | 20,876,228 | 2.03894530× | 1,213.347 | — |

## Published direct-library baselines

The [original table](../../bench/BASELINES.md) used Python ctypes on CPU 0, three shuffled encode rounds and 15 decode observations. The referee measures from the parent's start message to the worker's reply. Timing boundaries and load differ. The current controls reproduced all 114 published compressed-file hashes. The rows below were recomputed from [the archived observations](../../bench/baselines_zen5.json) using the same file hashes as the signed runs.

### Silesia

| Codec and level | Packed bytes | Ratio | Decode MB/s | Encode MB/s |
|:--|--:|--:|--:|--:|
| misa77-1 | 99,073,179 | 2.13921247× | 3,128.005 | 171.214 |
| misa77-3 | 90,279,080 | 2.34759348× | 5,257.445 | 60.574 |
| misa77-6 | 68,546,286 | 3.09190464× | 3,095.289 | 1.278 |
| zstd-1 | 73,229,468 | 2.89417069× | 641.201 | 224.772 |
| lz4-1 | 100,296,726 | 2.11311564× | 2,190.440 | 297.535 |
| lz4-9 | 77,889,824 | 2.72100474× | 2,124.723 | 18.203 |

### Sealed holdout

| Codec and level | Packed bytes | Ratio | Decode MB/s | Encode MB/s |
|:--|--:|--:|--:|--:|
| misa77-1 | 25,562,215 | 1.66517209× | 4,546.121 | 210.679 |
| misa77-3 | 24,341,340 | 1.74869120× | 5,493.462 | 55.057 |
| misa77-6 | 19,423,926 | 2.19139462× | 2,805.131 | 1.457 |
| zstd-1 | 19,773,227 | 2.15268287× | 818.462 | 228.400 |
| lz4-1 | 26,139,539 | 1.62839471× | 2,628.922 | 314.378 |
| lz4-9 | 20,876,228 | 2.03894530× | 2,200.940 | 16.976 |

## Interoperability and exact capacities

- C++ reproduced all **19/19** original byte strings from the Lean frames and rejected all **25/25** malformed byte strings exported from `Tests.badCases`. The harness checked manifest lengths and FNV-1a fingerprints.
- Lean 4.37.1 decoded and byte-compared **57/57** C++ streams, all 19 fixtures at each level. 44 streams also matched the original frame byte-for-byte. The [format](../../competitors/astra_lean/SPEC.md) permits different valid parses. See [per-frame results](compatibility.json).
- The ABI returns zero for both an empty output and a rejection. The [test binary](checks.cpp) separately checks successful parsing of the empty frame and rejection of its truncated version.
- Clang AddressSanitizer and UndefinedBehaviorSanitizer passed [18,752 differential cases, 613 round trips and 517 independent minimum-size comparisons](sanitizer.log). The differential tests include long escapes, malformed planes, maximum command count, random substitutions and short capacities.
- The referee checked 57 original-file encodes, 57 warmups, 285 timed decodes and 627 mutations across AS64 levels. All reports passed `python3 verify.py --report`, including signatures and corpus seals. The Lean proof applies to the reference codec. The C++ implementation has empirical interoperability and bounds tests.

### Mutations across both corpora

| Level | Rejected | Accepted with changed output | Accepted unchanged | Failed |
|--:|--:|--:|--:|--:|
| 1 | 174 | 34 | 1 | 0 |
| 3 | 177 | 31 | 1 | 0 |
| 6 | 181 | 27 | 1 | 0 |

AS64 has no checksum. A mutation can create another valid frame. The referee checked for crashes and dirty rejections on mutations without an external oracle. The separate scalar differential tests checked acceptance and bytes.

## Implementation and profiling

The [C++20 implementation](as64_avx512.cpp) resets history at 65,535-byte boundaries, emits raw data on a tie, checks the exact side-plane lengths and requires EOF after the zero terminator.

- Level 1 uses a six-byte hash and skips ahead in long literal runs.
- Level 3 follows up to 64 candidates in a four-byte hash chain and defers a match when the next position has a better score.
- Level 6 minimizes serialized cost within each fixed block. Deleting suffixes right to left exposes the longest previous match among the two remaining neighbours. A separate search covers every cheaper distance through 256. The suffix dynamic program includes all length prices at 7, 262, 19 and 274, the unextended literal tail and the 8-byte directory. Equal byte costs favour fewer commands. This does not optimize the choice of block boundaries.

The decoder reconstructs metadata in 64-command batches. GFNI extracts the match field, byte expansion restores the sparse streams, and byte compression lists exceptional lanes when an extension needs a word. Saturating prefix sums determine positions and expose overflow before stores. Distance checks compare the biased offset with the available block history. VPERMB assembles a periodic tile for short overlap and advances by a multiple of the period. The 16-, 32- and 64-byte copies have explicit room checks and a checked tail path.

The shipped disassembly contains `vgf2p8affineqb` (1), `vpexpandb` (3), `vpcompressb` (1), `vpermb` (2). Counts are static instruction sites.

The [public tuning log](public_trials.json) records seven rotated direct-call passes on CPU 4 over identical early level 3 streams. Compare within each row because system load changed between tests. All numbers below are Silesia decode MB/s.

| Experiment | First version | Alternate version |
|:--|--:|--:|
| Scalar offsets vs vector offsets, both 32/32 | 1,198 | 1,404 |
| Fixed 32/32 Clang vs adaptive GCC | 3,473 | 3,573 |
| Adaptive GCC vs fourfold unrolling | 3,627 | 3,607 |
| One group vs 12 groups precomputed | 1,753 | 1,666 |

In the same compiler comparison, adaptive Clang measured 3,434 MB/s. The final choice uses GCC with one group at a time. The later lazy search reduced the complete Silesia stream from 87,547,989 to 86,876,977 bytes. No sealed file was opened for tuning.

A second build produced a byte-identical shared object. The timings measure the total effect of each change. These tests recorded no hardware branch or store-forwarding counters.

## Generation 2

1. Test eight-byte literal copies on text-heavy batches. Measure the extra repair rate and cycles per command.
2. Investigate another near-distance source on equal-cost matches when it avoids an overlap. Keep the packed byte count fixed.
3. Compare adaptive block boundaries with 65,535-byte pieces before revising the format. A larger history or entropy-coded literals would require a new format and new proofs.

## Reproduce and verify

Run from this directory. The supplied binary was built with GCC 15.2.0 targeting `znver5`. The scripts keep temporary files here on D. The build script accepts an output parameter so a rebuild can be compared without replacing the signed candidate.

```bash
bash build.sh tmp/rebuilt.so
cmp as64_astra.so tmp/rebuilt.so
python3 -B summarize.py --reverify
```

For the cross-check use PowerShell 7 with the installed Lean toolchain and the existing read-only reference build.

```powershell
.\cross.ps1
```

The following WSL commands run the sanitizer harness and produce fresh reports using a new prefix. Referee reports cannot be overwritten.

```bash
bash sanitize.sh
bash run_referee.sh repeat_
bash run_controls.sh repeat_
python3 -B summarize.py --prefix repeat_ --reverify
```

The [machine-readable results](summary.json) include per-pass speeds, encode nanoseconds, binary digests, signed report digests and ephemeral public-key digests. Retain the digests independently to detect replacement of an entire bundle.

- Candidate SHA-256 `2634480a87b3fa5a5f6261c2414f82224451f6c745ffe3020e26480d9079dd49`
- Source SHA-256 `1b30c8844b391e257c9b12ce47729379e5a2e88525f114ff3a3ce99604bbc8e5`
- Corpus seal SHA-256 `1df77a00a55dfa5a82b22a55443b8bef0b45b1f1ba57d1a214c6af7dee867ec7`

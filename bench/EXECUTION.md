# Execution record

## Validation

The primary run completed 627 independent full-file encodes and 3,135 timed decodes. Each encode also had an untimed full decode. Each decode had to match the original byte for byte and by SHA-256.

The C++ referee independently reproduced all 209 compressed stream hashes. It tested 2,299 modified streams across the two corpora, including 1,045 checked against the portable misa77 implementation. The CLI smoke run separately compared zstd CLI and library behavior. All signed reports passed independent signature and accounting checks.

Modified streams can still be valid. A changed output records acceptance under the documented codec contract. It does not count as successful corruption detection.

| Signed report | CPU | Files | Modifications | Rejected | Changed bytes | Identical bytes | Failures |
|:--|--:|--:|--:|--:|--:|--:|--:|
| [lz4-1](referee/reports/lz4-1.json) | 20 | 19 | 209 | 120 | 83 | 6 | 0 |
| [lz4-9](referee/reports/lz4-9.json) | 20 | 19 | 209 | 121 | 86 | 2 | 0 |
| [misa77-1](referee/reports/misa77-1.json) | 20 | 19 | 209 | 137 | 72 | 0 | 0 |
| [misa77-11](referee/reports/misa77-11.json) | 20 | 19 | 209 | 158 | 51 | 0 | 0 |
| [misa77-13](referee/reports/misa77-13.json) | 20 | 19 | 209 | 166 | 43 | 0 | 0 |
| [misa77-3](referee/reports/misa77-3.json) | 20 | 19 | 209 | 143 | 66 | 0 | 0 |
| [misa77-6](referee/reports/misa77-6.json) | 20 | 19 | 209 | 159 | 50 | 0 | 0 |
| [zstd-1](referee/reports/zstd-1.json) | 20 | 19 | 209 | 174 | 35 | 0 | 0 |
| [zstd-11](referee/reports/zstd-11.json) | 20 | 19 | 209 | 179 | 30 | 0 | 0 |
| [zstd-19](referee/reports/zstd-19.json) | 20 | 19 | 209 | 180 | 29 | 0 | 0 |
| [zstd-3](referee/reports/zstd-3.json) | 20 | 19 | 209 | 182 | 27 | 0 | 0 |
| [zstd-cli-smoke](referee/reports/zstd-cli-smoke.json) | 20 | 1 | 11 | 10 | 1 | 0 | 0 |

## Scheduling

The baseline clock interval was 2026-12-25T08:05:07.942496+00:00 through 2026-12-25T08:52:59.324385+00:00. Wall-clock measurements include scheduler delays. No sample was removed or adjusted.

The initial run ended with 488 saved observations. The remaining 139 completed in a resumed process after replaying the seeded order. Both processes used CPU 0. The pause between them was outside all codec timers.

| Process | Saved observations | Scheduled s | Waiting s |
|:--|--:|--:|--:|
| Initial | 488 | 1880.8 | 287.8 |
| Resumed 1 | 139 | 374.0 | 0.4 |

Counters cover process activity including warmup and verification. The [initial readings](evidence/scheduling.csv) use the last available sample before interruption. The resumed readings come from the final saved observation. They reflect Linux run queues and cannot isolate the effects of host frequency or VM scheduling.

- Round 1 had approximately 236.4 seconds of run-queue delay.
- Round 2 had approximately 25.1 seconds of run-queue delay.

These estimates use the closest five-second sample to each complete round boundary in the initial process. Round three spans the interruption.

## Verification commands

```bash
python3 -B verify.py
python3 -B referee/test_referee.py
sha256sum --check --quiet BENCH.sha256
```

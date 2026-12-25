# Zen 5 compression baselines

AMD Ryzen 9 9955HX under WSL2 Ubuntu, pinned to logical CPU 0. Single-threaded library calls on preloaded, independent files. Reported rates are decimal MB/s of original bytes.

Measured from 2026-12-25T08:05:07.942496+00:00 to 2026-12-25T08:52:59.324385+00:00. 627 full-file encodes, 3135 timed decodes and 627 full warmup decodes passed byte comparison and SHA-256. Each first-round file and level also had a 256 KiB prefix warmup.

Each encode rate uses all bytes divided by summed wall time for one of 3 shuffled rounds. Decode uses the same calculation at each of 5 pass positions per round (15 observations). The IQR is Q3 minus Q1 using inclusive interpolation. No observations were discarded. File I/O, allocation of harness buffers, prefaulting and verification are outside the clock. Library work and the Python ctypes call are inside. Scheduling and frequency vary in WSL.

All three builds use `-O3 -march=native`. misa77 0.9.0 dispatches to upstream AVX2 assembly. zstd 1.6.0 uses a standard frame, and LZ4 1.12.0 uses a raw block with external length (default at 1, HC at 9). No directory or container overhead is added.

The measurement process resumed after 488 saved observations, with 139 remaining. The interruption fell outside the codec timers. WSL scheduling varied substantially, especially in the first round. See the [execution record](EXECUTION.md) for per-process counters and the [interactive comparison](baselines.html) for the medians.

## Silesia

12 files, 211,938,580 original bytes. Ratio equals original bytes divided by compressed bytes.

| Codec | Level | Packed bytes | Ratio | Encode median | Min – max | IQR | Decode median | Min – max | IQR |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| misa77 | 1 | 99,073,179 | 2.13921247 | 171.214 | 151.482 – 207.367 | 27.942 | 3128.005 | 2012.572 – 4091.804 | 985.210 |
| misa77 | 3 | 90,279,080 | 2.34759348 | 60.574 | 41.009 – 60.945 | 9.968 | 5257.445 | 4141.570 – 5739.557 | 860.578 |
| misa77 | 6 | 68,546,286 | 3.09190464 | 1.278 | 0.938 – 1.432 | 0.247 | 3095.289 | 1991.916 – 3964.666 | 1250.946 |
| misa77 | 11 | 58,068,445 | 3.64980636 | 21.935 | 17.074 – 23.967 | 3.446 | 1593.533 | 1189.676 – 1942.787 | 547.228 |
| misa77 | 13 | 52,417,522 | 4.04327736 | 1.099 | 0.739 – 1.126 | 0.193 | 1581.829 | 1158.564 – 1899.819 | 500.274 |
| zstd | 1 | 73,229,468 | 2.89417069 | 224.772 | 165.169 – 242.433 | 38.632 | 641.201 | 441.249 – 801.726 | 254.070 |
| zstd | 3 | 66,137,723 | 3.20450373 | 143.277 | 97.569 – 155.204 | 28.818 | 594.181 | 449.023 – 726.859 | 149.013 |
| zstd | 11 | 57,975,832 | 3.65563671 | 17.739 | 14.590 – 18.316 | 1.863 | 665.351 | 438.740 – 699.012 | 168.951 |
| zstd | 19 | 52,891,946 | 4.00701044 | 1.423 | 1.054 – 1.482 | 0.214 | 576.618 | 373.261 – 637.029 | 162.183 |
| lz4 | 1 | 100,296,726 | 2.11311564 | 297.535 | 262.261 – 364.519 | 51.129 | 2190.440 | 1474.953 – 2553.457 | 757.365 |
| lz4 | 9 | 77,889,824 | 2.72100474 | 18.203 | 10.886 – 18.268 | 3.691 | 2124.723 | 1107.124 – 2391.428 | 1013.691 |

## Sealed holdout

7 files, 42,565,487 original bytes. Ratio equals original bytes divided by compressed bytes.

| Codec | Level | Packed bytes | Ratio | Encode median | Min – max | IQR | Decode median | Min – max | IQR |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| misa77 | 1 | 25,562,215 | 1.66517209 | 210.679 | 103.717 – 229.858 | 63.071 | 4546.121 | 1832.747 – 5178.407 | 1878.757 |
| misa77 | 3 | 24,341,340 | 1.74869120 | 55.057 | 21.756 – 58.331 | 18.288 | 5493.462 | 1205.945 – 6312.265 | 2930.489 |
| misa77 | 6 | 19,423,926 | 2.19139462 | 1.457 | 0.407 – 1.486 | 0.540 | 2805.131 | 353.732 – 3640.933 | 2770.435 |
| misa77 | 11 | 14,483,369 | 2.93892167 | 19.878 | 6.971 – 20.395 | 6.712 | 1381.898 | 513.515 – 1631.473 | 779.132 |
| misa77 | 13 | 12,384,994 | 3.43685972 | 1.082 | 0.444 – 1.161 | 0.359 | 1872.224 | 648.194 – 2108.650 | 962.191 |
| zstd | 1 | 19,773,227 | 2.15268287 | 228.400 | 58.330 – 247.759 | 94.715 | 818.462 | 177.995 – 927.798 | 680.289 |
| zstd | 3 | 18,646,918 | 2.28270897 | 118.855 | 46.465 – 123.802 | 38.668 | 669.554 | 217.418 – 717.373 | 435.175 |
| zstd | 11 | 16,197,375 | 2.62792502 | 14.488 | 4.643 – 14.826 | 5.092 | 597.504 | 200.487 – 663.684 | 394.878 |
| zstd | 19 | 13,214,886 | 3.22102567 | 1.296 | 0.482 – 1.537 | 0.528 | 494.972 | 150.231 – 534.747 | 325.364 |
| lz4 | 1 | 26,139,539 | 1.62839471 | 314.378 | 153.977 – 365.811 | 105.917 | 2628.922 | 1057.463 – 2952.220 | 1496.343 |
| lz4 | 9 | 20,876,228 | 2.03894530 | 16.976 | 6.833 – 17.718 | 5.443 | 2200.940 | 904.951 – 2250.041 | 1124.451 |

## Reproduction

From this directory in WSL run `taskset -c 0 python3 run_baselines.py`. See [README.md](README.md) for builds, seals, the referee and validation. The [machine-readable results](baselines_zen5.json) contain all file hashes, timings in nanoseconds, per-file summaries, source revisions, CPU flags and aggregate samples.

Corpus seal file SHA-256 `1df77a00a55dfa5a82b22a55443b8bef0b45b1f1ba57d1a214c6af7dee867ec7`.

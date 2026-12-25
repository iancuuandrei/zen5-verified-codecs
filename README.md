# Zen 5 AVX-512 Formally Verified Codecs (`Lean 4.37.1` + `C++20`)

Three independent, clean-from-source lossless compression formats **formally proved lossless in Lean 4.37.1 (`0 sorry`, `0 admit`, standard axioms `[propext, Classical.choice, Quot.sound]` only)** and implemented in **C++20 with native AMD Zen 5 AVX-512 / GFNI / VBMI2** intrinsics, evaluated on the real **212 MB Silesia Corpus** and a **42.5 MB blind sealed holdout** through a tamper-evident ECDSA-signed C++20 referee.

---

## Highlights

| Codec | Format | Formal Proof (`Lean 4.37.1`) | C++20 Zen 5 AVX-512 Highlights | Verified Highlight (Same-Clock A/B Referee) |
|---|---|---|---|---|
| **AS64** | `AS64` (`competitors/astra_lean/`, `arena/island_astra/`) | 699 lines (`Init` only), 7 theorems, `0 sorry` | 64 commands/ZMM, GFNI + `VPEXPANDB` + `VPCOMPRESSB` + `VPERMB` periodic matches | **Beats `misa77 -3`** on both **Silesia (+19.25% A/B speed, `2.440×` vs `2.348×`)** and **Blind Holdout (+29.35% A/B speed, `1.824×` vs `1.749×`)** |
| **NeonZ5** | `Z5PK` v1 (`competitors/neon_lean/`, `arena/island_neon/`) | 4,667 lines, machine-checked `RANS32`/`RANS16` + `copyMatchLoop_periodic`, `0 sorry` | 4-column SOA (`off_lo`/`off_hi`), branchless `VPERMB`, interleaved ZMM rANS | **Beats `zstd -11`** on Blind Holdout in **both ratio (`2.6799×` vs `2.6279×`, −314 KiB)** and **same-clock decode speed (`1.91×` faster)**; `L3` (`2.3936×`) beats `zstd -3` & `misa77 -6` in ratio |
| **ZPK1 / ZPK1-Turbo** | `ZPK1` (`SPEC.md`, `lean/`, `arena/island_neon_zpk1_turbo/`) | 475 def + 813 proof lines, verified by `leanchecker`, 32 golden + 2,100 mutations, `0 sorry` | Zero-gather **12-ZMM-resident 64/128-lane rANS** + Analytical 8-bit Simplex Lagrange Viterbi DP | **`ZPK1-Turbo -3`** (`2.3572×` Holdout) **beats both `zstd -3` (`7.18×` faster, `2.2827×`) and `misa77 -6` (`3.68×` faster, `2.1914×`)** in **both ratio and A/B speed**; `L6` reaches `2.3805×` Holdout / `2.9796×` Silesia |

---

## Formal Verification Summary (Zero `sorry`, Standard Axioms Only)

Every format specification and lossless round-trip theorem builds cleanly from scratch with Lean 4.37.1 (`lake build`, exit 0, zero warnings) and passes `Audit.lean` (`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

1. **`ZPK1` (`lean/ZenPack/`)**:
   - `ZenPack.decode_encode_roundtrip : decode (encode input) = .ok input` (unconditional)
   - `ZenPack.decodeLz_encode` (covers arbitrary valid LZ parses including overlapping `dist < len`)
   - `ZenPack.ransDecode_encode` (64-lane interleaved 8-bit rANS round-trip for any valid frequency table)
   - Independently replayed by `leanchecker`; non-vacuous compression witness verified in the kernel.
2. **`AS64` (`competitors/astra_lean/`)**:
   - `Astra.decode_encode_roundtrip`, `Astra.compressed_block_roundtrip`, `Astra.compressed_stream_roundtrip`, `Astra.overlapping_match_roundtrip`, `Astra.overlap_witness`
   - Zero external dependencies (`Init` only), 65,793 exhaustive small-input checks + 540,672 native SIMD checks.
3. **`NeonZ5 / Z5PK` (`competitors/neon_lean/`)**:
   - Machine-checked `RANS32`/`RANS16` round-trip proof (`RansProof.lean`) and `copyMatchLoop_periodic` proof for single-instruction `VPERMB` periodic expansion.

All C++20 `.so` codecs were differentially cross-decoded bidirectionally against their compiled Lean 4 reference executables (`C++ -> Lean` and `Lean -> C++`) and fuzz-tested against malformed & single-byte mutated bitstreams under `PROT_NONE` guard pages with **0 failures**.

---

## Published Unloaded Zen 5 Reference Baselines (`bench/BASELINES.md`)

Measured on **AMD Ryzen 9 9955HX** (WSL2 Ubuntu, pinned to logical CPU 0, single-threaded, preloaded files, 15 timed decode passes per file; see [bench/BASELINES.md](bench/BASELINES.md) and [bench/baselines_zen5.json](bench/baselines_zen5.json)):

| Codec | Level | Silesia Ratio | Silesia Decode Median (MB/s) | Holdout Ratio | Holdout Decode Median (MB/s) |
|:--|--:|--:|--:|--:|--:|
| `lz4` | 1 | `2.113×` | `2,190.4` | `1.628×` | `2,628.9` |
| `misa77` | 3 | `2.348×` | `5,257.4` | `1.749×` | `5,493.5` |
| `misa77` | 6 | `3.092×` | `3,095.3` | `2.191×` | `2,805.1` |
| `misa77` | 11 | `3.650×` | `1,593.5` | `2.939×` | `1,381.9` |
| `misa77` | 13 | `4.043×` | `1,581.8` | `3.437×` | `1,872.2` |
| `zstd` | 1 | `2.894×` | `641.2` | `2.153×` | `818.5` |
| `zstd` | 3 | `3.205×` | `594.2` | `2.283×` | `669.6` |
| `zstd` | 11 | `3.656×` | `665.4` | `2.628×` | `597.5` |

### Note on Methodology & Reproducibility
- Candidate codec evaluations in `arena/*/reports/` were signed by the tamper-evident C++20 referee (`bench/referee/referee.cpp`) and verified by `bench/verify.py`.
- Because candidate referee runs occurred under heavy multi-core background load (CPU 0 throttling to ~0.44–0.65 GHz), **all speed comparisons above are reported strictly from co-located, interleaved same-clock A/B referee runs** against fresh `misa77` and `zstd` runs executed back-to-back on the same pinned core.
- Raw corpus files (Silesia 212 MB and sealed holdout 42.5 MB) and compiled binaries are excluded from this repository; `bench/corpora/silesia.sha256`, `bench/prepare_corpora.py`, `bench/referee/`, and all signed `.json` + `.sig` + `.pub.pem` referee reports are included for independent verification.

---

## Repository Layout

```text
.
├── SPEC.md                           # ZPK1 bitstream specification
├── lean/                             # ZPK1 Lean 4.37.1 spec, proofs, Audit.lean, VectorGen
├── competitors/
│   ├── astra_lean/                   # AS64 Lean 4.37.1 spec, proofs, Audit.lean
│   └── neon_lean/                    # NeonZ5 (Z5PK) Lean 4.37.1 spec & proofs
├── arena/
│   ├── island_astra/                 # AS64 C++20 AVX-512/GFNI + signed referee reports
│   ├── island_neon/                  # NeonZ5 C++20 AVX-512 + signed referee reports
│   └── island_neon_zpk1_turbo/       # ZPK1-Turbo 12-ZMM rANS + Lagrange Viterbi + signed reports
└── bench/
    ├── BASELINES.md                  # Unloaded Zen 5 CPU-0 baselines (misa77, zstd, lz4)
    ├── baselines_zen5.json           # Machine-readable baseline timings & hashes
    ├── verify.py                     # ECDSA + SHA-256 report verifier
    └── referee/                      # Tamper-evident C++20 referee & plugin ABI (codec.h)
```

---

## Quick Verification

### 1. Replay the Lean 4 Formal Proofs (`0 sorry`)
```bash
# ZPK1
cd lean && lake build && lake env lean ZenPack/Audit.lean

# AS64
cd competitors/astra_lean && lake build && lake env lean Audit.lean

# NeonZ5 (Z5PK)
cd competitors/neon_lean && lake build && lake env lean Audit.lean
```

### 2. Verify Signed Referee Reports
```bash
python3 bench/verify.py arena/island_neon_zpk1_turbo/reports/zpk1_turbo_l3.json
python3 bench/verify.py arena/island_neon/report_L6.json
```

### 3. Build Referee & Candidate Plugins (Linux / WSL2 on Zen 5)
```bash
cd bench/referee && ./build.sh
# Build any candidate .so (e.g. AS64):
cd ../../arena/island_astra && ./build.sh
```

## License

Apache License 2.0 — see [LICENSE](LICENSE).

#!/usr/bin/env bash
set -e
export TMPDIR=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/tmp
mkdir -p "$TMPDIR"
cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench
OUT=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/tmp

print_report() {
    python3 - "$1" "$2" <<'PY'
import json, sys, statistics
d = json.load(open(sys.argv[1]))
tag = sys.argv[2]
s = d["summary"]["silesia"]
print(f"=== {tag:14s} | ratio={s['ratio']:.4f}x | comp={s['compressed_bytes']:10d} | dec_med={s['median_MB_s']:7.1f} MB/s (min={s['min_MB_s']:.1f} max={s['max_MB_s']:.1f}) ===")
for f in d["files"]:
    orig = f["original_bytes"]
    comp = f["compressed_bytes"]
    ns = sorted(f["decode_ns"])
    med_mb = orig / (ns[len(ns)//2] / 1e3)
    best_mb = orig / (ns[0] / 1e3)
    print(f"  {f['file']:10s} ratio={orig/comp:6.3f}x  comp={comp:10d}  med={med_mb:7.1f}  best={best_mb:7.1f} MB/s")
PY
}

print_report "$OUT/dev_silesia_l1_gcc.json" "l1_gcc"

rm -f "$OUT"/dev_silesia_l3_*.json* "$OUT"/dev_silesia_l6_*.json* "$OUT"/dev_silesia_misa3.json*
referee/referee --lib referee/misa77.so --level 3 --cpu 0 --passes 3 --flips 1 --suite silesia --report "$OUT/dev_silesia_misa3.json"
print_report "$OUT/dev_silesia_misa3.json" "misa77_l3"

referee/referee --lib ../arena/island_neon_zpk1_turbo/zpk1_neon_turbo_gcc.so --level 3 --cpu 0 --passes 3 --flips 1 --suite silesia --report "$OUT/dev_silesia_l3_gcc.json"
print_report "$OUT/dev_silesia_l3_gcc.json" "l3_gcc"

referee/referee --lib ../arena/island_neon_zpk1_turbo/zpk1_neon_turbo_clang.so --level 3 --cpu 0 --passes 3 --flips 1 --suite silesia --report "$OUT/dev_silesia_l3_clang.json"
print_report "$OUT/dev_silesia_l3_clang.json" "l3_clang"

referee/referee --lib ../arena/island_neon_zpk1_turbo/zpk1_neon_turbo_gcc.so --level 6 --cpu 0 --passes 3 --flips 1 --suite silesia --report "$OUT/dev_silesia_l6_gcc.json"
print_report "$OUT/dev_silesia_l6_gcc.json" "l6_gcc"

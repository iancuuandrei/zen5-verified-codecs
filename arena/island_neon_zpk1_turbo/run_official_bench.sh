#!/usr/bin/env bash
set -e
export TMPDIR=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/tmp
DIR=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo
OUT="$DIR/reports"
mkdir -p "$TMPDIR" "$OUT"
rm -f "$OUT"/*.json*

# Rebuild final zpk1_neon_turbo.so and run golden suite + smoke oracle check
cd "$DIR"
g++ -std=c++20 -O3 -march=native -Wall -Wextra test_golden.cpp -o test_golden
./test_golden
g++ -std=c++20 -O3 -march=native -fvisibility=hidden -fPIC -shared zpk1_neon_turbo.cpp -o zpk1_neon_turbo.so
g++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_scalar_oracle.cpp -o zpk1_scalar_oracle.so

# Also cross-verify latest L1/L3/L6 build through Lean zpk_ref.exe
g++ -std=c++20 -O3 -march=native -Wall -Wextra zpk1_encode_file.cpp -o zpk1_encode_file
ZPK_REF=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/.lake/build/bin/zpk_ref.exe
GOLDEN=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden
mkdir -p tmp/cross_final
for name in short_distances distance_65536 prose_600000 code_300000 json_200000 records_160000; do
    for lvl in 1 3 6; do
        ./zpk1_encode_file "$GOLDEN/${name}.bin" "tmp/cross_final/${name}_l${lvl}.zpk" "$lvl"
        "$ZPK_REF" decode "tmp/cross_final/${name}_l${lvl}.zpk" "tmp/cross_final/${name}_l${lvl}.dec"
        cmp -s "$GOLDEN/${name}.bin" "tmp/cross_final/${name}_l${lvl}.dec"
    done
done
echo "FINAL BUILD LEAN CROSS-DECODE CHECK: 18/18 PASS!"

cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench
CAND=../arena/island_neon_zpk1_turbo/zpk1_neon_turbo.so
ORAC=../arena/island_neon_zpk1_turbo/zpk1_scalar_oracle.so

# Quick oracle agreement check on smoke for L1, L3, L6
for lvl in 1 3 6; do
    referee/referee --lib "$CAND" --oracle "$ORAC" --level "$lvl" --cpu 0 --passes 3 --suite smoke --report "$OUT/smoke_oracle_l${lvl}.json"
    python3 verify.py --report "$OUT/smoke_oracle_l${lvl}.json"
done

run_and_verify() {
    local name="$1"
    shift
    local rpt="$OUT/${name}.json"
    echo "============================================================"
    echo ">>> RUNNING: $name"
    echo "============================================================"
    if referee/referee "$@" --cpu 0 --passes 5 --suite all --report "$rpt"; then
        python3 verify.py --report "$rpt"
        python3 - "$rpt" "$name" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
name = sys.argv[2]
dur = d["finished_unix"] - d["started_unix"]
for corp, s in d["summary"].items():
    print(f"  [{name}] {corp:14s} | files={s['files']:2d} | orig={s['original_bytes']:10d} | comp={s['compressed_bytes']:10d} | ratio={s['ratio']:.4f}x | dec_med={s['median_MB_s']:7.1f} MB/s (min={s['min_MB_s']:.1f} max={s['max_MB_s']:.1f} iqr={s['iqr_MB_s']:.1f}) | muts={s['mutations']} rej={s['rejected']} fail={s['failed_cases']} | dur={dur}s")
PY
    else
        echo "WARNING: $name exited non-zero!"
    fi
}

# Official ZPK1-Turbo Levels 1, 3, 6
run_and_verify zpk1_turbo_l1 --lib "$CAND" --level 1
run_and_verify zpk1_turbo_l3 --lib "$CAND" --level 3
run_and_verify zpk1_turbo_l6 --lib "$CAND" --level 6

# Fresh A/B runs of zstd -3, misa77 -11, misa77 -6
run_and_verify ab_zstd_l3    --lib referee/zstd.so   --level 3
run_and_verify ab_misa77_l11 --lib referee/misa77.so --level 11
run_and_verify ab_misa77_l6  --lib referee/misa77.so --level 6

echo "=== OFFICIAL BENCHMARK SUITE COMPLETE! ==="

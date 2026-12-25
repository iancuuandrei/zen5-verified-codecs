#!/usr/bin/env bash
set -e
export TMPDIR=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/tmp
cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo

g++ -std=c++20 -O3 -march=native -Wall -Wextra test_golden.cpp -o test_golden
./test_golden

g++ -std=c++20 -O3 -march=native -Wall -Wextra zpk1_encode_file.cpp -o zpk1_encode_file
g++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_neon_turbo.cpp -o zpk1_neon_turbo_gcc.so
clang++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_neon_turbo.cpp -o zpk1_neon_turbo_clang.so
g++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_scalar_oracle.cpp -o zpk1_scalar_oracle.so
cp zpk1_neon_turbo_gcc.so zpk1_neon_turbo.so

# Cross-decode C++ encoded files (Levels 1, 3, 6) with formally verified Lean zpk_ref.exe!
ZPK_REF=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/.lake/build/bin/zpk_ref.exe
GOLDEN=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden
mkdir -p tmp/cross
echo "=== Cross-Decoding C++ ZPK1-Turbo -> Lean zpk_ref.exe ==="
for name in empty one_byte zeros_64 period3_150 short_distances match_lengths literal_lengths distance_65536 random_262145 zeros_1000000 two_symbols skewed prose_600000 code_300000 json_200000 records_160000; do
    for lvl in 1 3 6; do
        ./zpk1_encode_file "$GOLDEN/${name}.bin" "tmp/cross/${name}_l${lvl}.zpk" "$lvl"
        "$ZPK_REF" decode "tmp/cross/${name}_l${lvl}.zpk" "tmp/cross/${name}_l${lvl}.dec"
        cmp -s "$GOLDEN/${name}.bin" "tmp/cross/${name}_l${lvl}.dec"
    done
    echo "  PASS cross-decode (L1/L3/L6): $name"
done
echo "ALL 48 CROSS-DECODES (16 fixtures x 3 levels) BIT-EXACT WITH LEAN zpk_ref!"

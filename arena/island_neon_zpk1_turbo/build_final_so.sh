#!/usr/bin/env bash
set -e
export TMPDIR=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/tmp
cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo

g++ -std=c++20 -O3 -march=native -Wall -Wextra test_golden.cpp -o test_golden
./test_golden

g++ -std=c++20 -O3 -march=native -fvisibility=hidden -fPIC -shared zpk1_neon_turbo.cpp -o zpk1_neon_turbo.so
g++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_scalar_oracle.cpp -o zpk1_scalar_oracle.so
cp zpk1_neon_turbo.so zpk1_neon_turbo_gcc.so

echo "=== Phase B loop of exec_lz_sequences<false,false,false> ==="
objdump -d zpk1_neon_turbo.so | awk '/<.*exec_lz_sequencesILb0ELb0ELb0/,/^$/' | grep -A 55 "55c0:\|55d0:\|55e0:\|cmp.*%r\|vmovdqu" | head -n 65 || true

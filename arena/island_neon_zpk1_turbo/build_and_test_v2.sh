#!/usr/bin/env bash
set -e
export TMPDIR=/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/tmp
cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo

g++ -std=c++20 -O3 -march=native -Wall -Wextra test_golden.cpp -o test_golden
./test_golden

g++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_neon_turbo.cpp -o zpk1_neon_turbo_gcc.so
clang++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_neon_turbo.cpp -o zpk1_neon_turbo_clang.so
g++ -std=c++20 -O3 -march=native -fPIC -shared zpk1_scalar_oracle.cpp -o zpk1_scalar_oracle.so
cp zpk1_neon_turbo_gcc.so zpk1_neon_turbo.so

echo "=== ZMM spills check in rans_finish_single (GCC & Clang) ==="
echo "GCC:" $(objdump -d zpk1_neon_turbo_gcc.so | awk '/<.*rans_finish_single/,/^$/' | grep -c "zmm.*rsp" || true)
echo "Clang:" $(objdump -d zpk1_neon_turbo_clang.so | awk '/<.*rans_finish_single/,/^$/' | grep -c "zmm.*rsp" || true)

g++ -std=c++20 -O3 -march=native profile_zpk1.cpp -o profile_zpk1
./profile_zpk1 /mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/prose_600000.bin
./profile_zpk1 /mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/code_300000.bin
./profile_zpk1 /mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/records_160000.bin

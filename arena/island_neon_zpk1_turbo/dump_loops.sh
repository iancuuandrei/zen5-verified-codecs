#!/usr/bin/env bash
cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo
echo "=== GCC rans_finish_single ==="
objdump -d zpk1_neon_turbo_gcc.so | awk '/<.*rans_finish_single/,/^$/' | head -n 95
echo "=== CLANG rans_finish_single ==="
objdump -d zpk1_neon_turbo_clang.so | awk '/<.*rans_finish_single/,/^$/' | head -n 95
echo "=== GCC exec_lz_sequences (first 90 lines) ==="
objdump -d zpk1_neon_turbo_gcc.so | awk '/<.*exec_lz_sequencesILb0ELb0/,/^$/' | head -n 90
echo "=== CLANG exec_lz_sequences (first 90 lines) ==="
objdump -d zpk1_neon_turbo_clang.so | awk '/<.*exec_lz_sequencesILb0ELb0/,/^$/' | head -n 90

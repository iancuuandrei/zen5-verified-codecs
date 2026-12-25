#!/usr/bin/env bash
cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo
echo "=== GCC exec_lz_sequences symbols ==="
nm -C zpk1_neon_turbo_gcc.so | grep exec_lz_sequences
echo "=== GCC exec_lz_sequences<false, false, false> Phase B loop ==="
objdump -d zpk1_neon_turbo_gcc.so | awk '/<.*exec_lz_sequencesILb0ELb0ELb0/,/^$/' | head -n 160

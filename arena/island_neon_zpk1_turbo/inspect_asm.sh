#!/usr/bin/env bash
set -e
cd /mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo
for so in zpk1_neon_turbo_gcc.so zpk1_neon_turbo_clang.so; do
    echo "================ $so ================"
    for fn in rans_finish_single rans_decode_dual exec_lz_sequences; do
        echo "--- $fn ---"
        objdump -d "$so" | awk "/<.*${fn}/,/^$/" | grep -E "zmm.*rsp|rsp.*zmm|ymm.*rsp|rsp.*ymm" | head -n 20 || true
        echo "total lines:" $(objdump -d "$so" | awk "/<.*${fn}/,/^$/" | wc -l)
    done
done

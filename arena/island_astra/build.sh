#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/tmp"
ulimit -c 0
g++ -std=c++20 -O3 -march=native -fPIC -shared as64_avx512.cpp -o "${1:-as64_astra.so}"
objdump -d -C -M intel "${1:-as64_astra.so}" >tmp/as64.asm
for op in vgf2p8affineqb vpexpandb vpcompressb vpermb; do
    grep -m 1 -E "[[:space:]]$op[[:space:]]" tmp/as64.asm
done
sha256sum as64_avx512.cpp "${1:-as64_astra.so}"

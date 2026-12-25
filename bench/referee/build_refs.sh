#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p tmp
export TMPDIR="$PWD/tmp"
flags=(-std=c++20 -O3 -march=native -Wall -Wextra -Wl,-z,defs -Wl,--exclude-libs,ALL -fPIC -shared referee/references.cpp)
g++ "${flags[@]}" -DMISA -Ithird_party/misa77/include third_party/misa77/build/libmisa77.a -o referee/misa77.so
g++ "${flags[@]}" -DZSTD -Ithird_party/zstd/lib third_party/zstd/lib/libzstd.a -o referee/zstd.so
g++ "${flags[@]}" -DLZ4 -Ithird_party/lz4/lib third_party/lz4/lib/liblz4.a -o referee/lz4.so
sha256sum referee/{misa77,zstd,lz4}.so

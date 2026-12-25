#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p tmp
export TMPDIR="$PWD/tmp"
g++ -std=c++20 -O3 -march=x86-64 -Wall -Wextra -Wl,-z,defs -Wl,--exclude-libs,ALL -fPIC -shared \
    -Ithird_party/misa77/include -Ithird_party/misa77/src referee/portable.cpp \
    third_party/misa77/build/libmisa77.a -o referee/misa77_portable.so
sha256sum referee/misa77_portable.so

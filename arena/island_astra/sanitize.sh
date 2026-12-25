#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/tmp"
ulimit -c 0
clang++ -std=c++20 -O1 -g -march=native -fsanitize=address,undefined \
    -fno-sanitize-recover=all -fno-omit-frame-pointer checks.cpp -o tmp/checks
ASAN_OPTIONS=quarantine_size_mb=32 tmp/checks | tee sanitizer.log

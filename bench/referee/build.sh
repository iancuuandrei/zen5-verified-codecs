#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p ../tmp reports
export TMPDIR="$PWD/../tmp"
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -Werror referee.cpp -lcrypto -ldl -o ../tmp/referee
mv -f ../tmp/referee ./referee
sha256sum referee | tee referee_sha256.txt
sha256sum referee.cpp codec.h seal.hpp worker.hpp build.sh > source_sha256.txt

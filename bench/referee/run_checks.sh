#!/usr/bin/env bash
# Single referee at a time. Run from any path. Never overwrite signed results.
set -euo pipefail
cd "$(dirname "$0")/.."
dest="${1:-referee/reports}"
core="${2:-0}"
mkdir -p "$dest" tmp
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/tmp/cache"
check() {
    local codec="$1" level="$2"
    shift 2
    referee/referee --cpu "$core" --lib "referee/$codec.so" --level "$level" "$@" \
        --report "$dest/$codec-$level.json"
}
check misa77 3 --oracle referee/misa77_portable.so
check zstd 3
check lz4 1
referee/referee --cpu "$core" --cli referee/zstd_cli.sh --oracle referee/zstd.so \
    --suite smoke --level 3 --report "$dest/zstd-cli-smoke.json"
check misa77 11 --oracle referee/misa77_portable.so
check misa77 1 --oracle referee/misa77_portable.so
check lz4 9
check zstd 1
check zstd 11
check zstd 19
check misa77 6 --oracle referee/misa77_portable.so
check misa77 13 --oracle referee/misa77_portable.so

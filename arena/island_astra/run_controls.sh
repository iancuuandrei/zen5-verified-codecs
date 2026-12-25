#!/usr/bin/env bash
# The main script already runs the primary misa77 -3 control adjacent to AS64 -3.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/tmp" PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
prefix="${1:-}"
[[ "$prefix" != *[!0-9a-zA-Z_-]* ]] || exit 2
out=../arena/island_astra
cd ../../bench
run_control() {
    local lib="$1" level="$2" base="$out/${prefix}reference_${1}_L${2}"
    if [[ -e "$base.json" || -e "$base.log" ]]; then
        echo "Report or log already exists: $base. Choose a fresh prefix." >&2
        exit 2
    fi
    echo "Starting $base at $(date -u +%FT%TZ)"
    referee/referee --lib "referee/$lib.so" --level "$level" --cpu 0 --suite all --passes 5 \
        --report "$base.json" 2> "$base.log" || { tail -n 4 "$base.log" >&2; exit 1; }
    python3 verify.py --report "$base.json"
}
run_control zstd 1
run_control lz4 1
run_control lz4 9
run_control misa77 1
run_control misa77 6
echo "Completed at $(date -u +%FT%TZ)"

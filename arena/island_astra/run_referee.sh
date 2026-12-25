#!/usr/bin/env bash
# Run in Ubuntu WSL. The referee owns all access to the blind evaluation set.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/tmp" PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
case "${1:-}" in
  ""|[a-zA-Z0-9_-]*) prefix="${1:-}" ;;
  *) exit 2 ;;
esac
[[ "$prefix" != *[!0-9a-zA-Z_-]* ]] || exit 2
out=../arena/island_astra
cd ../../bench
run_one() {
    local lib="$1" level="$2" base="$out/$prefix$3"
    if [[ -e "$base.json" || -e "$base.log" ]]; then
        echo "Report or log already exists: $base. Choose a fresh prefix." >&2
        exit 2
    fi
    echo "Starting $base at $(date -u +%FT%TZ)"
    AS64_TIME_ENCODE=1 referee/referee --lib "$lib" --level "$level" --cpu 0 --suite all --passes 5 \
        --report "$base.json" 2> "$base.log" || { tail -n 4 "$base.log" >&2; exit 1; }
    python3 verify.py --report "$base.json"
    python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["summary"],flush=True)' "$base.json"
}
run_one "$out/as64_astra.so" 1 report_L1
run_one "$out/as64_astra.so" 3 report_L3
run_one referee/misa77.so 3 reference_misa77_L3
run_one "$out/as64_astra.so" 6 report_L6
echo "Completed at $(date -u +%FT%TZ)"

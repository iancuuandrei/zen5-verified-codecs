#!/bin/bash
# POSIX stream adapter. Run from the bench directory. 'exec' preserves the
# single-process contract. Read stderr separately from the compressed stream.
set -eu
binary=third_party/zstd/programs/zstd
case "$1" in
    encode) exec "$binary" -q --single-thread --no-asyncio --no-check "-$2" -c ;;
    decode) exec "$binary" -q --single-thread --no-asyncio -d -c ;;
    *) exit 126 ;;
esac

#!/usr/bin/env bash
# Ubuntu/WSL, GNU make, GCC, OpenSSL development headers, CMake and Python 3.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tmp third_party
export TMPDIR="$PWD/tmp" TMP="$PWD/tmp" TEMP="$PWD/tmp" XDG_CACHE_HOME="$PWD/tmp/cache"
export PYTHONDONTWRITEBYTECODE=1
jobs="${JOBS:-6}"
checkout() {
    local repo="$1" name="$2" rev="$3" tag="$4" path="third_party/$2"
    if [[ ! -d "$path/.git" ]]; then
        git init -q "$path"
        git -C "$path" remote add origin "https://github.com/$repo.git"
        git -C "$path" fetch --depth 1 origin "$tag"
        git -C "$path" checkout --detach FETCH_HEAD
    fi
    [[ "$(git -C "$path" rev-parse HEAD)" == "$rev" ]] || { echo "unexpected $name revision"; exit 1; }
    git -C "$path" diff --quiet HEAD -- || { echo "modified $name source"; exit 1; }
}
misa=8abad1d7ef6ba3a2ebac0277654f512f3334e017
checkout welcome-to-the-sunny-side/misa77 misa77 "$misa" "$misa"
checkout facebook/zstd zstd 916e8e70b33317d469a41ee837e47317807815c8 refs/tags/v1.6.0
checkout lz4/lz4 lz4 36f36d0f3e59668936da3d2b3a48e85cd1613062 refs/tags/v1.12.0
cmake -S third_party/misa77 -B third_party/misa77/build -DCMAKE_BUILD_TYPE=Release \
    -DMISA77_MARCH=native -DCMAKE_POSITION_INDEPENDENT_CODE=ON
cmake --build third_party/misa77/build -j"$jobs"
# DrvFS does not support GNU make FIFO jobservers.
make --jobserver-style=pipe -C third_party/zstd -j"$jobs" CFLAGS='-O3 -march=native -fPIC' lib-release zstd-release
make --jobserver-style=pipe -C third_party/lz4 -j"$jobs" CFLAGS='-O3 -march=native -fPIC' lib lz4
third_party/misa77/build/misa version
third_party/zstd/programs/zstd --version
third_party/lz4/programs/lz4 --version
bash referee/build_refs.sh
bash referee/build_portable.sh
python3 prepare_corpora.py
bash referee/build.sh

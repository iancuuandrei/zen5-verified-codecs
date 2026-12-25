#!/usr/bin/env python3
"""Single-core in-memory codec measurements. Run in WSL with taskset -c 0."""
import argparse
import ctypes as C
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
SEAL = "1df77a00a55dfa5a82b22a55443b8bef0b45b1f1ba57d1a214c6af7dee867ec7"
LEVELS = {"misa77": [1, 3, 6, 11, 13], "zstd": [1, 3, 11, 19], "lz4": [1, 9]}
CORPORA = {"silesia": 12, "holdout_sealed": 7}
now = time.perf_counter_ns


def check(ok, error):
    if not ok:
        raise RuntimeError(error)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def read_inputs():
    root = Path("corpora")
    seals = (root / "seals.sha256").read_bytes()
    check(digest(seals) == SEAL, "seal mismatch")
    items = {}
    for folder, count in CORPORA.items():
        mf = (root / (folder + ".sha256")).read_bytes()
        check((digest(mf) + "  " + folder + ".sha256\n").encode() in seals, "changed manifest")
        files = {f: h for h, f in (line.split("  ") for line in mf.decode().splitlines())}
        base = root / folder
        check(len(files) == count and set(files) == {x.name for x in base.iterdir()}, "input set")
        for f, h in files.items():
            src = (base / f).read_bytes()
            check(digest(src) == h, f"wrong source hash {f}")
            items[folder, f] = (src, h)
    return items


def load_codec(name):
    lib = C.CDLL(str(ROOT / "referee" / (name + ".so")))
    params = [C.c_void_p, C.c_size_t] * 2
    lib.codec_encode.argtypes = params + [C.c_int]
    lib.codec_decode.argtypes = params
    lib.codec_encode.restype = lib.codec_decode.restype = C.c_size_t
    return lib.codec_encode, lib.codec_decode


def measure(api, level, src, h, packed, out, passes):
    enc, dec = api
    n = len(src)
    cap = 2*n + 65536
    # Touch input and destination pages before timing. Use the same buffers across calls.
    check(digest(src) == h, "input changed")
    C.memset(packed, 0x5a, cap)
    start = now()
    size = enc(src, n, packed, cap, level)
    enc_ns = now() - start
    check(0 < size <= cap, "encoder error")
    coded = digest(memoryview(packed)[:size])
    times = []
    for i in range(passes + 1):
        C.memset(out, (i+37) % 256, n)
        start = now()
        m = dec(packed, size, out, n)
        elapsed = now() - start
        check(m == n and digest(memoryview(out)[:n]) == h and C.string_at(out, n) == src,
              "round trip mismatch")
        if i:
            times.append(elapsed)
    check(digest(memoryview(packed)[:size]) == coded, "decoder modified input")
    return dict(original_bytes=n, compressed_bytes=size, ratio=n/size, sha256=h,
                compressed_sha256=coded, decoded_sha256=h, encode_ns=enc_ns, decode_ns=times)


def stats(samples):
    l, median, u = statistics.quantiles(samples, n=4, method="inclusive")
    return dict(median=median, min=min(samples), max=max(samples), q1=l, q3=u, iqr=u-l,
                samples=samples)


def summarize(rounds, passes):
    sizes = {sum(x["compressed_bytes"] for x in r) for r in rounds}
    check(len(sizes) == 1, "non-repeatable size")
    n = sum(x["original_bytes"] for x in rounds[0])
    c = sizes.pop()
    enc = [n*1000/sum(x["encode_ns"] for x in r) for r in rounds]
    dec = [n*1000/sum(x["decode_ns"][p] for x in r) for r in rounds for p in range(passes)]
    return dict(original_bytes=n, compressed_bytes=c, ratio=n/c,
                encode_MB_s=stats(enc), decode_MB_s=stats(dec))


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def run(args):
    os.sched_setaffinity(0, {0})
    check(os.sched_getaffinity(0) == {0}, "pinning failed")
    items = read_inputs()
    max_n = max(len(src) for src, _ in items.values())
    packed = C.create_string_buffer(2*max_n+65536)
    out = C.create_string_buffer(max_n)
    keys = [(name, level) for name, levels in LEVELS.items() for level in levels]
    api = {name: load_codec(name) for name in LEVELS}
    sources = {}
    for name in LEVELS:
        revision = subprocess.check_output(["git", "-C", "third_party/"+name, "rev-parse", "HEAD"], text=True).strip()
        sources[name] = dict(commit=revision, adapter_sha256=digest(Path(f"referee/{name}.so").read_bytes()))
    meta = dict(start=utc(), kernel=platform.release(), cpuinfo=Path("/proc/cpuinfo").read_text().split("\n\n")[0],
                python=platform.python_version(), compiler=subprocess.check_output(["g++", "--version"], text=True).splitlines()[0],
                flags="-O3 -march=native -fPIC", versions=sources, cpu=0, rounds=args.rounds, seed=72051,
                decode_passes=args.passes, unit="decimal MB/s", seal=SEAL, script_sha256=digest(Path(__file__).read_bytes()),
                clock="perf_counter_ns", warmup="256 KiB prefix per file and level before round 1, full untimed decode before each batch",
                framing="independent files; misa77 native, zstd frame, lz4 raw block with external length",
                quartiles="inclusive linear interpolation", schedule="shuffle file order, then shuffle codec-level pairs per file")
    rng = random.Random(meta["seed"])
    records = []
    seen = {}
    with open("tmp/baselines.progress.jsonl", "w", buffering=1) as log:
        print(json.dumps(meta), file=log)
        for r in range(args.rounds):
            files = list(items)
            rng.shuffle(files)
            for folder, f in files:
                src, h = items[folder, f]
                rng.shuffle(keys)
                for name, level in keys:
                    if r == 0:
                        prefix = src[:262144]
                        measure(api[name], level, prefix, digest(prefix), packed, out, 0)
                    x = measure(api[name], level, src, h, packed, out, args.passes)
                    key = (folder, f, name, level)
                    check(seen.setdefault(key, x["compressed_sha256"]) == x["compressed_sha256"], "bitstream drift")
                    x.update(corpus=folder, file=f, codec=name, level=level, round=r+1)
                    records.append(x)
                    print(json.dumps(x), file=log)
                print(utc(), r+1, folder, f, len(records), flush=True)
                check(os.sched_getaffinity(0) == {0} and len(os.listdir("/proc/self/task")) == 1, "thread contract")
    meta["finish"] = utc()
    check(len(records) == len(keys)*len(items)*args.rounds, "incomplete run")
    check(digest(Path(__file__).read_bytes()) == meta["script_sha256"], "script changed")
    summary = []
    for folder in CORPORA:
        for name, levels in LEVELS.items():
            for level in levels:
                group = [x for x in records if (x["corpus"], x["codec"], x["level"]) == (folder, name, level)]
                def aggregate(rows):
                    return summarize([[x for x in rows if x["round"] == r+1] for r in range(args.rounds)], args.passes)
                entry = dict(corpus=folder, codec=name, level=level, **aggregate(group))
                entry["files"] = {f: aggregate([x for x in group if x["file"] == f])
                                  for d, f in items if d == folder}
                summary.append(entry)
    result = dict(metadata=meta, summary=summary, observations=records)
    Path("tmp/completed.json").write_text(json.dumps(result, indent=2) + "\n")
    Path("tmp/completed.json").replace("baselines_zen5.json")
    from render_baselines import render
    render(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--rounds", default=3, type=int)
    parser.add_argument("--passes", default=5, type=int)
    args = parser.parse_args()
    check(args.rounds >= 3 and args.passes >= 1, "require >=3 rounds and >=1 decode pass")
    Path("tmp").mkdir(exist_ok=True)
    run(args)

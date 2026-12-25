#!/usr/bin/env python3
"""Public Silesia only. Direct in-process diagnostics, never official scores."""
import argparse, ctypes as ct, hashlib, json, statistics, time
from pathlib import Path
from common import codec, buffer

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('library', type=Path)
    parser.add_argument('level', type=int)
    parser.add_argument('--cache', type=Path)
    parser.add_argument('--pack', action='store_true')
    parser.add_argument('--passes', type=int, default=7)
    parser.add_argument('--limit', type=int)
    parser.add_argument('--save', type=Path)
    args = parser.parse_args()
    lib = codec(args.library)
    if args.cache:
        args.cache.mkdir(exist_ok=True, parents=True)
    data = []
    b = p = elapsed = 0
    for f in sorted(Path('../../bench/corpora/silesia').iterdir()):
        raw = f.read_bytes()[:args.limit]
        size = len(raw)
        cache = args.cache / f'{f.name}.as64' if args.cache else None
        if not cache or args.pack:
            dest = buffer(2*size+65536)
            t = time.perf_counter_ns()
            cnt = lib.codec_encode(raw, size, dest, len(dest), args.level)
            elapsed += time.perf_counter_ns()-t
            assert cnt > 0
            packed = dest.raw[:cnt]
            if cache: cache.write_bytes(packed)
        else:
            packed = cache.read_bytes()
        dest = buffer(size)
        got = lib.codec_decode(packed, len(packed), dest, size)
        if got!=size or raw!=dest.raw:
            bad = next((i for i,(x,y) in enumerate(zip(raw,dest.raw)) if x!=y),None)
            raise RuntimeError(f'{f} wrote {got}/{size}, first difference at {bad}')
        data.append((f.name,packed,dest,size))
        b+=size
        p+=len(packed)
    print(f'{args.library} L{args.level} {b} bytes / {p} bytes = {b/p:.5f}x    encode {b*1000/elapsed if elapsed else 0:.2f} MB/s',flush=True)
    ns = {key:[] for key,*_ in data}
    for _ in range(args.passes):
        for key,packed,dest,size in data:
            t = time.perf_counter_ns()
            got = lib.codec_decode(packed,len(packed),dest,size)
            ns[key].append(time.perf_counter_ns()-t)
            assert got==size
    for key,packed,dest,size in data:
        print(f'{key:10s} {size/len(packed):6.3f}x  {size*1000/statistics.median(ns[key]):8.1f} MB/s')
    rates=[1000*b/sum(t) for t in zip(*ns.values())]
    print('decode MB/s',round(statistics.median(rates),2),[round(x,2) for x in rates],flush=True)
    if args.save:
        args.save.write_text(json.dumps(dict(library_sha256=hashlib.sha256(args.library.read_bytes()).hexdigest(),
                       level=args.level,original=b,packed=p,encode_ns=elapsed,decode_ns=ns,
                       median_MB_s=statistics.median(rates),ratio=b/p),indent=2)+'\n')

if __name__=='__main__': main()

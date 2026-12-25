#!/usr/bin/env python3
"""Check all Lean vectors and write independently encoded frames for the Lean checker."""
import ctypes as ct
import hashlib, json, struct, sys
from pathlib import Path
from common import codec, buffer

src = Path('../../competitors/astra_lean')
libpath = Path(sys.argv[1] if len(sys.argv)>1 else 'as64_astra.so')
lib = codec(libpath)
gold = json.loads((src/'golden_vectors.json').read_text())
assert len(gold['vectors']) == 19
outdir = Path('tmp/cross')
outdir.mkdir(parents=True,exist_ok=True)
news = []
def fnv(b):
    h = 14695981039346656037
    for v in b:
        h = ((h^v)*1099511628211) & ((1<<64)-1)
    return f'{h:016x}'

def check(wire, raw):
    dst = buffer(b'\x5a'*(len(raw)+64), len(raw)+64)
    got = lib.codec_decode(wire,len(wire),ct.byref(dst,32),len(raw))
    assert got==len(raw) and dst.raw==32*b'\x5a'+raw+32*b'\x5a'
    if raw:
        short = buffer(len(raw))
        assert not lib.codec_decode(wire,len(wire),short,len(raw)-1)
        assert short.raw[-1]==0

for v in gold['vectors']:
    raw = (src/v['input']).read_bytes()
    frame = (src/v['frame']).read_bytes()
    assert len(raw)==v['input_bytes'] and fnv(raw)==v['input_fnv1a64']
    assert len(frame)==v['frame_bytes'] and fnv(frame)==v['frame_fnv1a64']
    check(frame, raw)
    for level in (1,3,6):
        dst = buffer(2*len(raw)+65536)
        n = lib.codec_encode(raw,len(raw),dst,len(dst),level)
        assert n and n<=len(raw)+4*((len(raw)+65534)//65535)+8
        data = dst.raw[:n]
        check(data,raw)
        # Exact-size and short encode buffers, with a suffix canary.
        for cap in (n,n-1):
            d = buffer(cap+32)
            m = lib.codec_encode(raw,len(raw),d,cap,level)
            assert m == (n if n==cap else 0)
            assert d.raw[cap:]==bytes(32)
            if m: assert d.raw[:m]==data
        path = f"L{level}_{v['name']}.as64"
        (outdir/path).write_bytes(data)
        news.append(dict(file=path,frame_bytes=n,level=level,plain=v['input'],
                         sha256=hashlib.sha256(data).hexdigest(),
                         reference_identical=frame==data))
for i in range(25):
    b = Path(f'tmp/bad_{i}.as64').read_bytes()
    dst = buffer(131072)
    # Large capacity prevents accidental "rejection" by a too small buffer.
    assert lib.codec_decode(b,len(b),dst,len(dst))==0,i
print('C++ decoded 19/19 reference frames and rejected 25/25 actual Check.lean cases.')
print('C++ rechecked 57/57 emitted frames and exact/short capacities.')
Path('tmp/emitted.json').write_text(json.dumps(dict(
    codec_sha256=hashlib.sha256(libpath.read_bytes()).hexdigest(),
    golden_sha256=hashlib.sha256((src/'golden_vectors.json').read_bytes()).hexdigest(),
    decoded=19,malformed_rejected=25,emitted=news),indent=2)+'\n')

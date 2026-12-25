#!/usr/bin/env python3
"""Rotate candidate order over identical public cached streams; report all passes."""
from common import codec, buffer
import sys,time,json,hashlib,statistics,os
from pathlib import Path
import argparse
p=argparse.ArgumentParser()
p.add_argument('cache',type=Path)
p.add_argument('libs',nargs='+')
p.add_argument('--save',type=Path)
p.add_argument('--passes',type=int,default=5)
p.add_argument('--limit',type=int)
a=p.parse_args()
data=[]
for f in sorted(Path('../../bench/corpora/silesia').iterdir()):
    raw=f.read_bytes()
    wire=(a.cache/(f.name+'.as64')).read_bytes()
    if a.limit:
        i=4; n=0
        while n<a.limit and (v:=int.from_bytes(wire[i:i+2],'little')):
            n+=v
            i+=4+int.from_bytes(wire[i+2:i+4],'little')
        raw=raw[:n]
        wire=wire[:i]+bytes(4)
    dst=buffer(len(raw))
    data.append((f.name,wire,dst,len(raw),raw))
libs=[codec(f) for f in a.libs]
count=len(libs)
total=sum(k[3] for k in data)
for lib,fn in zip(libs,a.libs):
    for key,wire,dst,n,raw in data:
        if lib.codec_decode(wire,len(wire),dst,n)!=n or dst.raw!=raw:
            raise RuntimeError(f'{fn} {key} mismatch')
print(f'Prechecked {total} bytes. CPU {os.sched_getaffinity(0)}',flush=True)
rows=[{k:[] for k,*_ in data} for _ in libs]
for i in range(a.passes):
    times=[0]*count
    for j,(k,wire,dst,n,_) in enumerate(data):
        for r in range(count):
            v=(i+j+r)%count
            t=time.perf_counter_ns()
            got=libs[v].codec_decode(wire,len(wire),dst,n)
            dt=time.perf_counter_ns()-t
            if got!=n: raise RuntimeError('invalid length')
            rows[v][k].append(dt)
            times[v]+=dt
    print(i,[round(total*1000/t,1) for t in times],flush=True)
res={}
for f,row in zip(a.libs,rows):
    med=statistics.median(1000*total/sum(r) for r in zip(*row.values()))
    print(f,round(med,2),[round(n*1000/statistics.median(row[k])) for k,_,_,n,_ in data])
    res[f]=dict(sha256=hashlib.sha256(Path(f).read_bytes()).hexdigest(),median_MB_s=med,decode_ns=row)
if a.save: a.save.write_text(json.dumps(dict(bytes=total,streams=str(a.cache),runs=res),indent=2)+'\n')

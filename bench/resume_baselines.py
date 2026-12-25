#!/usr/bin/env python3
"""Resume an interrupted run, preserving every completed observation and its order."""
import ctypes as C
import fcntl
import json
import os
from pathlib import Path
import platform
import random
import subprocess
import time
import run_baselines as b
from render_baselines import render


def schedule(meta, inputs):
    rng = random.Random(meta["seed"])
    pairs = [(c, l) for c, levels in b.LEVELS.items() for l in levels]
    for r in range(1, meta["rounds"]+1):
        files = list(inputs)
        rng.shuffle(files)
        for folder, name in files:
            rng.shuffle(pairs)
            for codec, level in pairs:
                yield r, folder, name, codec, level


def snapshot():
    return [time.time_ns(), *map(int, Path("/proc/self/schedstat").read_text().split())]


def main():
    os.sched_setaffinity(0, {0})
    tmp = Path("tmp")
    lock = (tmp / "resume.lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    b.check(not Path("baselines_zen5.json").exists(), "result already present")
    original = tmp / "baselines.progress.jsonl"
    journals = [original, *sorted(tmp.glob("continuation-*.jsonl"))]
    metadata, rows, resumes = None, [], []
    for journal in journals:
        with journal.open() as f:
            header = json.loads(next(f))
            if metadata is None:
                metadata = header
            else:
                b.check(header["retained"] == len(rows), "wrong continuation offset")
                resumes.append(header)
            rows.extend(map(json.loads, f))
    m = metadata
    b.check(m["script_sha256"] == b.digest(Path(b.__file__).read_bytes()) and m["seal"] == b.SEAL,
            "changed benchmark code or seals")
    b.check(m["cpu"] == 0 and platform.release() == m["kernel"] and m["python"] == platform.python_version(),
            "run environment changed")
    current = Path("/proc/cpuinfo").read_text().split("\n\n")[0]
    for field in ("model name", "flags"):
        def get(text):
            return next(x for x in text.splitlines() if x.startswith(field))
        b.check(get(m["cpuinfo"]) == get(current), "different CPU or ISA")
    for codec, ver in m["versions"].items():
        rev = subprocess.check_output(["git","-C","third_party/"+codec,"rev-parse","HEAD"],text=True).strip()
        b.check(rev == ver["commit"] and b.digest(Path(f"referee/{codec}.so").read_bytes()) ==
                ver["adapter_sha256"], "codec mismatch")
    inputs = b.read_inputs()
    jobs = list(schedule(m, inputs))
    passes = m["decode_passes"]
    seen = {}
    for i, x in enumerate(rows):
        job = (x["round"],x["corpus"],x["file"],x["codec"],x["level"])
        src, h = inputs[job[1:3]]
        b.check(job == jobs[i] and x["sha256"] == x["decoded_sha256"] == h and
                x["original_bytes"] == len(src) and len(x["decode_ns"]) == passes and
                min([x["encode_ns"],*x["decode_ns"]]) > 0, "invalid saved record")
        b.check(seen.setdefault(job[1:], x["compressed_sha256"]) == x["compressed_sha256"], "saved drift")
    print("Validated",len(rows),"of",len(jobs),"observations",flush=True)
    if len(rows) < len(jobs):
        remaining = jobs[len(rows):]
        maximum = max(len(src) for src,_ in inputs.values())
        packed = C.create_string_buffer(2*maximum+65536)
        out = C.create_string_buffer(maximum)
        api = {c:b.load_codec(c) for c in b.LEVELS}
        journal = tmp/f"continuation-{len(journals):03}.jsonl"
        header = dict(retained=len(rows),start=b.utc(),cpu=0,script_sha256=b.digest(Path(__file__).read_bytes()),
                      warmup="one untimed 256 KiB prefix per remaining codec-level at restart")
        resumes.append(header)
        journals.append(journal)
        warmed = set()
        with journal.open("x",buffering=1) as log:
            print(json.dumps(header), file=log)
            for job in remaining:
                r, folder, name, codec, level = job
                src,h = inputs[folder,name]
                if (codec,level) not in warmed or r == 1:
                    prefix = src[:262144]
                    b.measure(api[codec],level,prefix,b.digest(prefix),packed,out,0)
                    warmed.add((codec,level))
                x = b.measure(api[codec],level,src,h,packed,out,passes)
                b.check(seen.setdefault(job[1:],x["compressed_sha256"]) == x["compressed_sha256"], "drift")
                b.check(os.sched_getaffinity(0)=={0} and len(os.listdir("/proc/self/task"))==1,"thread contract")
                x.update(round=r,corpus=folder,file=name,codec=codec,level=level,schedstat=snapshot())
                rows.append(x)
                print(json.dumps(x),file=log)
                if len(rows)%11 == 0:
                    print(b.utc(),r,folder,name,len(rows),flush=True)
    b.check(len(rows) == len(jobs),"incomplete")
    m.update(finish=b.utc(),continuations=resumes,
             journal_sha256={str(p):b.digest(p.read_bytes()) for p in journals},
             schedstat_fields=["unix_ns","running_ns","runqueue_ns","timeslices"])
    summary = []
    for folder in b.CORPORA:
        for codec, levels in b.LEVELS.items():
            for level in levels:
                group = [x for x in rows if (x["corpus"],x["codec"],x["level"]) == (folder,codec,level)]
                def aggregate(part):
                    return b.summarize([[x for x in part if x["round"] == r] for r in range(1,m["rounds"]+1)],passes)
                entry = dict(corpus=folder,codec=codec,level=level,**aggregate(group))
                entry["files"] = {name:aggregate([x for x in group if x["file"]==name])
                                  for d,name in inputs if d==folder}
                summary.append(entry)
    result = dict(metadata=m,summary=summary,observations=rows)
    dest = tmp / "resumed.json"
    dest.write_text(json.dumps(result,indent=2)+"\n")
    dest.replace("baselines_zen5.json")
    render(result)


if __name__ == "__main__":
    main()

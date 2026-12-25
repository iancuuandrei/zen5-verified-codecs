#!/usr/bin/env python3
"""Summarize measured scheduler contention and independent referee coverage."""
import csv
from datetime import datetime
import json
from pathlib import Path

doc = json.loads(Path("baselines_zen5.json").read_text())
obs, meta = doc["observations"], doc["metadata"]
files = sorted(Path("referee/reports").glob("*.json"))
reports = [(p, json.loads(p.read_bytes())) for p in files]
main = [(p, d) for p,d in reports if d["suite"] == "all"]
if len(main) != 11 or any(not d["pass"] for p,d in reports):
    raise ValueError("incomplete or failed referee runs")
cases = [m for p,d in main for x in d["files"] for m in x["mutations"]]
oracle = sum("oracle_status" in m for m in cases)
n = sum(len(d["files"]) for p,d in main)
lines = ["# Execution record", "", "## Validation", "",
         f"The primary run completed {len(obs):,} independent full-file encodes and "
         f"{sum(len(x['decode_ns']) for x in obs):,} timed decodes. Each encode also had an untimed full decode. "
         "Each decode had to match the original byte for byte and by SHA-256.", "",
         f"The C++ referee independently reproduced all {n} compressed stream hashes. "
         f"It tested {len(cases):,} modified streams across the two corpora, including "
         f"{oracle:,} checked against the portable misa77 implementation. "
         "The CLI smoke run separately compared zstd CLI and library behavior. "
         "All signed reports passed independent signature and accounting checks.", "",
         "Modified streams can still be valid. A changed output records acceptance under the documented codec contract. "
         "It does not count as successful corruption detection.", "",
         "| Signed report | CPU | Files | Modifications | Rejected | Changed bytes | Identical bytes | Failures |",
         "|:--|--:|--:|--:|--:|--:|--:|--:|"]
for path, d in reports:
    def total(field):
        return sum(x[field] for x in d["summary"].values())
    lines.append(f"| [{path.stem}]({path}) | {d['cpu']} | {total('files')} | {total('mutations')} | "
                 f"{total('rejected')} | {total('accepted_changed')} | {total('accepted_identical')} | {total('failed_cases')} |")
lines.extend(["", "## Scheduling", "",
              f"The baseline clock interval was {meta['start']} through {meta['finish']}. "
              "Wall-clock measurements include scheduler delays. No sample was removed or adjusted.", ""])
if meta.get("continuations"):
    starts = [c["retained"] for c in meta["continuations"]] + [len(obs)]
    lines += [f"The initial run ended with {starts[0]} saved observations. The remaining "
              f"{len(obs)-starts[0]} completed in a resumed process after replaying the seeded order. "
              "Both processes used CPU 0. The pause between them was outside all codec timers.", "",
              "| Process | Saved observations | Scheduled s | Waiting s |", "|:--|--:|--:|--:|"]
    readings = list(csv.DictReader(Path("evidence/scheduling.csv").read_text().splitlines()))
    last = readings[-1]
    run = int(last["cpu_running_ns"])/1e9
    wait = int(last["runqueue_ns"])/1e9
    lines.append(f"| Initial | {starts[0]} | {run:.1f} | {wait:.1f} |")
    for i,c in enumerate(meta["continuations"]):
        end = starts[i+1]
        _,run,wait,_ = obs[end-1]["schedstat"]
        lines.append(f"| Resumed {i+1} | {end-starts[i]} | {run/1e9:.1f} | {wait/1e9:.1f} |")
    lines += ["", "Counters cover process activity including warmup and verification. "
              "The [initial readings](evidence/scheduling.csv) use the last available sample before interruption. "
              "The resumed readings come from the final saved observation. They reflect Linux run queues and "
              "cannot isolate the effects of host frequency or VM scheduling.", ""]
    current_wait=0
    for line in Path("evidence/measure.log").read_text().splitlines():
        stamp,r,_,_,n = line.split()
        if int(n) % (len(obs)//meta["rounds"]) == 0:
            stop = datetime.fromisoformat(stamp).timestamp()
            nearest = min(readings, key=lambda a: abs(int(a["unix_ns"])/1e9 - stop))
            val = int(nearest["runqueue_ns"])/1e9
            lines.append(f"- Round {r} had approximately {val-current_wait:.1f} seconds of run-queue delay.")
            current_wait=val
    lines += ["", "These estimates use the closest five-second sample to each complete round boundary in "
              "the initial process. Round three spans the interruption.", ""]
lines += ["## Verification commands", "", "```bash", "python3 -B verify.py",
          "python3 -B referee/test_referee.py", "sha256sum --check --quiet BENCH.sha256", "```", ""]
Path("EXECUTION.md").write_text("\n".join(lines))

#!/usr/bin/env python3
"""Render existing JSON without rerunning the benchmark."""
import json
from pathlib import Path


def render(result):
    meta, obs = result["metadata"], result["observations"]
    n, p = meta["rounds"], meta["decode_passes"]
    lines = ["# Zen 5 compression baselines", "",
             "AMD Ryzen 9 9955HX under WSL2 Ubuntu, pinned to logical CPU 0. "
             "Single-threaded library calls on preloaded, independent files. "
             "Reported rates are decimal MB/s of original bytes.", "",
             f"Measured from {meta['start']} to {meta['finish']}. "
             f"{len(obs)} full-file encodes, {len(obs)*p} timed decodes and "
             f"{len(obs)} full warmup decodes passed byte comparison and SHA-256. "
             "Each first-round file and level also had a 256 KiB prefix warmup.", "",
             f"Each encode rate uses all bytes divided by summed wall time for one of {n} shuffled rounds. "
             f"Decode uses the same calculation at each of {p} pass positions per round ({n*p} observations). "
             "The IQR is Q3 minus Q1 using inclusive interpolation. No observations were discarded. "
             "File I/O, allocation of harness buffers, prefaulting and verification are outside the clock. "
             "Library work and the Python ctypes call are inside. Scheduling and frequency vary in WSL.", "",
             "All three builds use `-O3 -march=native`. misa77 0.9.0 dispatches to upstream AVX2 assembly. "
             "zstd 1.6.0 uses a standard frame, and LZ4 1.12.0 uses a raw block with external length "
             "(default at 1, HC at 9). No directory or container overhead is added.", ""]
    if meta.get("continuations"):
        retained = meta["continuations"][0]["retained"]
        lines.extend([f"The measurement process resumed after {retained} saved observations, with "
                      f"{len(obs)-retained} remaining. The interruption fell outside the codec timers. "
                      "WSL scheduling varied substantially, especially in the first round. "
                      "See the [execution record](EXECUTION.md) for per-process counters and the "
                      "[interactive comparison](baselines.html) for the medians.", ""])
    for folder, title in [("silesia", "Silesia"), ("holdout_sealed", "Sealed holdout")]:
        rows = [r for r in result["summary"] if r["corpus"] == folder]
        lines.extend([f"## {title}", "",
                      f"{len(rows[0]['files'])} files, {rows[0]['original_bytes']:,} original bytes. "
                      "Ratio equals original bytes divided by compressed bytes.", "",
                      "| Codec | Level | Packed bytes | Ratio | Encode median | Min – max | IQR | Decode median | Min – max | IQR |",
                      "|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|"])
        for x in rows:
            def triple(st):
                return f"{st['median']:.3f} | {st['min']:.3f} – {st['max']:.3f} | {st['iqr']:.3f}"
            lines.append(f"| {x['codec']} | {x['level']} | {x['compressed_bytes']:,} | {x['ratio']:.8f} | "
                         f"{triple(x['encode_MB_s'])} | {triple(x['decode_MB_s'])} |")
        lines.append("")
    lines.extend(["## Reproduction", "", "From this directory in WSL run `taskset -c 0 python3 run_baselines.py`. "
                  "See [README.md](README.md) for builds, seals, the referee and validation. "
                  "The [machine-readable results](baselines_zen5.json) contain all file hashes, timings in nanoseconds, "
                  "per-file summaries, source revisions, CPU flags and aggregate samples.", "",
                  f"Corpus seal file SHA-256 `{meta['seal']}`.", ""])
    Path("BASELINES.md").write_text("\n".join(lines))


if __name__ == "__main__":
    render(json.loads(Path("baselines_zen5.json").read_text()))

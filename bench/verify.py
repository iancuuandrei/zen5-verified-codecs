#!/usr/bin/env python3
"""Independent verification of a completed benchmark and the signed referee runs."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
TMP = ROOT / "tmp"
TMP.mkdir(exist_ok=True)
os.environ["TMPDIR"] = str(TMP)
SEAL = "1df77a00a55dfa5a82b22a55443b8bef0b45b1f1ba57d1a214c6af7dee867ec7"
EXPECTED = {"misa77": (1, 3, 6, 11, 13), "zstd": (1, 3, 11, 19), "lz4": (1, 9)}
PAIRS = [(k, v) for k, values in EXPECTED.items() for v in values]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def h(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def check_manifest(path):
    path = Path(path)
    sp.run(["sha256sum", "--check", "--strict", "--quiet", path.name], cwd=path.parent, check=True)


def corpus():
    require(h("corpora/seals.sha256") == SEAL, "corpus seals changed")
    check_manifest("corpora/seals.sha256")
    inputs = {}
    for folder, count in (("silesia", 12), ("holdout_sealed", 7)):
        path = Path("corpora") / folder
        hashes = {f: digest for digest, f in
                  (x.split("  ") for x in path.with_suffix(".sha256").read_text().splitlines())}
        require(len(hashes) == count and set(hashes) == {x.name for x in path.iterdir()}, folder)
        for name, digest in hashes.items():
            f = path / name
            require(not f.is_symlink() and h(f) == digest, f)
            inputs[folder, name] = (f.stat().st_size, digest)
    return inputs


def close(x, y):
    require(math.isclose(x, y, rel_tol=1e-12, abs_tol=1e-9), (x, y))


def compare_stats(obj, values, short=False):
    a = sorted(values)

    def percentile(k):
        frac, whole = math.modf(k*(len(a)-1))
        lo = int(whole)
        return a[lo]*(1-frac)+a[min(lo+1, len(a)-1)]*frac
    for name, value in [("min", a[0]), ("max", a[-1]), ("median", percentile(.5)),
                        ("iqr", percentile(.75)-percentile(.25))]:
        close(obj[name + ("_MB_s" if short else "")], value)
    if not short:
        close(obj["q1"], percentile(.25))
        close(obj["q3"], percentile(.75))
    raw = obj["decode_MB_s" if short else "samples"]
    require(len(raw) == len(values), "sample count")
    for x, y in zip(raw, values):
        close(x, y)


def baseline(inputs):
    result = json.loads(Path("baselines_zen5.json").read_text())
    meta = result["metadata"]
    rounds, passes = meta["rounds"], meta["decode_passes"]
    require(meta["cpu"] == 0 and rounds >= 3 and passes >= 1 and meta["seal"] == SEAL, "run metadata")
    require(h("run_baselines.py") == meta["script_sha256"], "script changed")
    if meta.get("continuations"):
        saved = []
        for i, (path, expected) in enumerate(meta["journal_sha256"].items()):
            original = Path(path)
            require(original.parent == Path("tmp") and original.suffix == ".jsonl", "unexpected journal")
            archive = Path("evidence") / original.name
            require(h(archive) == expected, "changed archived measurements")
            with archive.open() as f:
                header = json.loads(next(f))
                if i:
                    require(header == meta["continuations"][i-1] and header["retained"] == len(saved),
                            "continuation does not match offset")
                    require(h("resume_baselines.py") == header["script_sha256"], "changed continuation script")
                else:
                    require(all(meta[k] == v for k,v in header.items()), "original journal metadata")
                saved.extend(map(json.loads, f))
        require(saved == result["observations"], "journal differs from reported measurements")
        from resume_baselines import schedule
        expected = list(schedule(meta, inputs))
        actual = [(x["round"],x["corpus"],x["file"],x["codec"],x["level"]) for x in saved]
        require(actual == expected, "shuffle order changed")
    for name, source in meta["versions"].items():
        require(source["adapter_sha256"] == h(f"referee/{name}.so"), "adapter changed")
        rev = sp.check_output(["git", "-C", f"third_party/{name}", "rev-parse", "HEAD"], text=True).strip()
        require(rev == source["commit"], name)
    rows, compressed = {}, {}
    for x in result["observations"]:
        key = x["corpus"], x["file"]
        pair = x["codec"], x["level"]
        index = key, pair, x["round"]
        require(index not in rows and pair in PAIRS and 1 <= x["round"] <= rounds, index)
        rows[index] = x
        size, digest = inputs[key]
        require(x["sha256"] == x["decoded_sha256"] == digest and x["original_bytes"] == size, index)
        require(len(x["decode_ns"]) == passes and min([x["encode_ns"], *x["decode_ns"]]) > 0, index)
        close(x["ratio"], size/x["compressed_bytes"])
        info = x["compressed_bytes"], x["compressed_sha256"]
        require(compressed.setdefault((key, pair), info) == info, "nondeterministic output")
    require(len(rows) == len(inputs)*len(PAIRS)*rounds, "incomplete matrix")

    def verify_aggregate(s, files, pair):
        n = sum(inputs[key][0] for key in files)
        c = sum(compressed[key, pair][0] for key in files)
        require((s["original_bytes"], s["compressed_bytes"]) == (n, c), "wrong totals")
        close(s["ratio"], n/c)
        enc, dec = [], []
        for r in range(1, rounds+1):
            chunk = [rows[key, pair, r] for key in files]
            enc.append(1000*n/sum(x["encode_ns"] for x in chunk))
            for p in range(passes):
                dec.append(1000*n/sum(x["decode_ns"][p] for x in chunk))
        compare_stats(s["encode_MB_s"], enc)
        compare_stats(s["decode_MB_s"], dec)

    groups = {(s["corpus"], (s["codec"], s["level"])): s for s in result["summary"]}
    require(len(groups) == len(result["summary"]) == 2*len(PAIRS), "summary count")
    for folder in ("silesia", "holdout_sealed"):
        files = [key for key in inputs if key[0] == folder]
        for pair in PAIRS:
            s = groups[folder, pair]
            verify_aggregate(s, files, pair)
            require(set(s["files"]) == {key[1] for key in files}, "file coverage")
            for key in files:
                verify_aggregate(s["files"][key[1]], [key], pair)
    from render_baselines import render
    with tempfile.TemporaryDirectory(dir=TMP) as out:
        os.chdir(out)
        try:
            render(result)
            require(h("BASELINES.md") == h(ROOT/"BASELINES.md"), "markdown drift")
        finally:
            os.chdir(ROOT)
    print(f"Verified {len(rows)} encodes, {len(rows)*passes} timed decodes, all summaries and Markdown")
    return compressed


def report(path, inputs, compressed=None):
    path = Path(path)
    check_manifest(str(path)+".sha256")
    sp.run(["openssl", "dgst", "-sha256", "-verify", str(path)+".pub.pem", "-signature",
            str(path)+".sig", path], check=True, stdout=sp.DEVNULL)
    doc = json.loads(path.read_text())
    require(doc["pass"] and not doc["error"], f"referee failed {path}")
    require(h("referee/referee") == doc["referee_sha256"], "referee changed")
    for role in ["candidate", "oracle"]:
        if doc[role]:
            require(h(doc[role]) == doc[role+"_sha256"], role+" changed")
    seen = set()
    suite = doc["suite"]
    if suite != "smoke":
        require(doc["corpus_seal_sha256"] == SEAL, "wrong corpus seal")
    count = 0
    for item in doc["files"]:
        key = item["corpus"], item["file"]
        require(key not in seen, key)
        seen.add(key)
        require(item["sha256"] == item["decoded_sha256"], "hash mismatch")
        if suite != "smoke":
            require((item["original_bytes"], item["sha256"]) == inputs[key], key)
        if compressed is not None and suite == "all":
            pair = Path(doc["candidate"]).stem, doc["level"]
            require((item["compressed_bytes"], item["compressed_sha256"]) == compressed[key, pair],
                    f"bitstream differs from baseline {key} {pair}")
        require(len(item["decode_ns"]) == doc["passes"] and min(item["decode_ns"]) > 0, "missing decode")
        require(len(item["mutations"]) == 4 + doc["flips"] + min(3,(item["compressed_bytes"]+3)//4),
                "mutation coverage")
        for m in item["mutations"]:
            require(m["pass"] and m["status"] in ("ok", "rejected"), m["case"])
            if doc["oracle"]:
                require(m["status"] == m["oracle_status"] and m.get("output_sha256") == m.get("oracle_sha256"),
                        "oracle disagreement")
            count += 1
    want = {("smoke", "fixture")} if suite == "smoke" else {k for k in inputs if suite in ("all", k[0])}
    require(seen == want and set(doc["summary"]) == {k[0] for k in want}, "missing report inputs")
    for folder, s in doc["summary"].items():
        files = [x for x in doc["files"] if x["corpus"] == folder]
        n = sum(x["original_bytes"] for x in files)
        c = sum(x["compressed_bytes"] for x in files)
        require((s["original_bytes"], s["compressed_bytes"], s["files"]) == (n,c,len(files)), "bad total")
        close(s["ratio"], n/c)
        compare_stats(s, [1000*n/sum(x["decode_ns"][i] for x in files) for i in range(doc["passes"])], True)
        cases = [(x["sha256"], m) for x in files for m in x["mutations"]]
        rejected = sum(m["status"] == "rejected" for _, m in cases)
        same = sum(m.get("output_sha256") == digest for digest, m in cases)
        require(s["failed_cases"] == 0 and s["mutations"] == len(cases) and s["rejected"] == rejected and
                s["accepted_identical"] == same and s["accepted_changed"] == len(cases)-same-rejected, "counts")
    print(f"{path} OK, {count} mutations")
    return doc


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", type=Path, help="check a single signed report")
    parser.add_argument("--reports-only", action="store_true")
    parser.add_argument("--expected-seal", help="trusted SHA-256 of BENCH.sha256")
    args = parser.parse_args()
    if args.expected_seal:
        require(h("BENCH.sha256") == args.expected_seal, "external digest mismatch")
    if args.expected_seal or (not args.report and not args.reports_only and Path("BENCH.sha256").exists()):
        check_manifest("BENCH.sha256")
    check_manifest("referee/referee_sha256.txt")
    check_manifest("referee/source_sha256.txt")
    inputs = corpus()
    if args.report:
        report(args.report, inputs)
        return
    compressed = None if args.reports_only else baseline(inputs)
    for codec, level in PAIRS:
        doc = report(f"referee/reports/{codec}-{level}.json", inputs, compressed)
        require(doc["level"] == level and doc["suite"] == "all" and
                doc["candidate_sha256"] == h(f"referee/{codec}.so"), "wrong reference")
        if codec == "misa77":
            require(doc["oracle_sha256"] == h("referee/misa77_portable.so"), "wrong portable reference")
    smoke = report("referee/reports/zstd-cli-smoke.json", inputs)
    require(smoke["oracle_sha256"] == h("referee/zstd.so") and
            smoke["candidate_sha256"] == h("referee/zstd_cli.sh"), "wrong CLI comparison")


if __name__ == "__main__":
    main()

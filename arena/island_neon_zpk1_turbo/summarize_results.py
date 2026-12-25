import json, os, subprocess

DIR = "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo"
RPT_DIR = os.path.join(DIR, "reports")

names = [
    ("zpk1_turbo_l1", "ZPK1-Turbo", 1),
    ("zpk1_turbo_l3", "ZPK1-Turbo", 3),
    ("zpk1_turbo_l6", "ZPK1-Turbo", 6),
    ("ab_zstd_l3",    "zstd (A/B)", 3),
    ("ab_misa77_l6",  "misa77 (A/B)", 6),
    ("ab_misa77_l11", "misa77 (A/B)", 11),
]

data = {}
for key, label, lvl in names:
    path = os.path.join(RPT_DIR, f"{key}.json")
    d = json.load(open(path))
    sha_txt = open(path + ".sha256").read().strip().split()[0]
    data[key] = {
        "label": label,
        "level": lvl,
        "report_file": f"reports/{key}.json",
        "report_sha256": sha_txt,
        "candidate_sha256": d["candidate_sha256"],
        "corpus_seal_sha256": d["corpus_seal_sha256"],
        "referee_sha256": d["referee_sha256"],
        "duration_s": d["finished_unix"] - d["started_unix"],
        "pass": d["pass"],
        "summary": d["summary"],
        "files": d["files"],
    }

# Print per-file Silesia & Holdout comparisons for ZPK1-Turbo L1/L3/L6 vs A/B baselines
for corpus in ["silesia", "holdout_sealed"]:
    print(f"\n==================== {corpus.upper()} ====================")
    for key, label, lvl in names:
        s = data[key]["summary"][corpus]
        print(f"{label:14s} L{lvl:<2d} | comp={s['compressed_bytes']:10d} | ratio={s['ratio']:.4f}x | dec_med={s['median_MB_s']:7.2f} MB/s (min={s['min_MB_s']:.1f} max={s['max_MB_s']:.1f} iqr={s['iqr_MB_s']:.1f}) | muts={s['mutations']} rej={s['rejected']} acc_chg={s['accepted_changed']} fail={s['failed_cases']}")
    print("\nPer-file compressed bytes & ratio (ZPK1-Turbo L1 / L3 / L6 vs zstd-3 / misa77-6 / misa77-11):")
    f_list = [f for f in data["zpk1_turbo_l6"]["files"] if f["corpus"] == corpus]
    hdr = f"{'File':16s} {'Orig':>10s} | {'ZPK-L1':>8s} {'ZPK-L3':>8s} {'ZPK-L6':>8s} | {'zstd-3':>8s} {'misa-6':>8s} {'misa-11':>8s} | {'L6 dec':>9s}"
    print(hdr)
    print("-" * len(hdr))
    for fi in f_list:
        fn = fi["file"]
        orig = fi["original_bytes"]
        def get_f(k):
            for x in data[k]["files"]:
                if x["corpus"] == corpus and x["file"] == fn:
                    return x
        f1 = get_f("zpk1_turbo_l1")
        f3 = get_f("zpk1_turbo_l3")
        f6 = get_f("zpk1_turbo_l6")
        fz = get_f("ab_zstd_l3")
        fm6 = get_f("ab_misa77_l6")
        fm11 = get_f("ab_misa77_l11")
        ns6 = sorted(f6["decode_ns"])
        dec6 = orig / (ns6[len(ns6)//2] / 1e3)
        print(f"{fn:16s} {orig:10d} | {orig/f1['compressed_bytes']:7.3f}x {orig/f3['compressed_bytes']:7.3f}x {orig/f6['compressed_bytes']:7.3f}x | {orig/fz['compressed_bytes']:7.3f}x {orig/fm6['compressed_bytes']:7.3f}x {orig/fm11['compressed_bytes']:7.3f}x | {dec6:7.1f}MB/s")

# Write machine-readable summary.json
summary_out = {
    "island": "island_neon_zpk1_turbo",
    "model": "Gemini 4 Neon XHigh",
    "codec": "ZPK1-Turbo",
    "format": "ZPK1 (Lean 4 formally verified spec)",
    "binary": "zpk1_neon_turbo.so",
    "binary_sha256": data["zpk1_turbo_l1"]["candidate_sha256"],
    "compiler": "g++ (Ubuntu 15.2.0) -std=c++20 -O3 -march=native -fvisibility=hidden -fPIC -shared",
    "cpu": "AMD Ryzen 9 9955HX (Zen 5 AVX-512 VBMI/VBMI2) under WSL2 Ubuntu, pinned to CPU 0",
    "verification": {
        "lean_golden_valid": {"passed": 32, "failed": 0},
        "lean_golden_malformed_and_control": {"passed": 28, "failed": 0},
        "lean_golden_mutations": {"passed": 2100, "failed": 0},
        "roundtrip_l1_l3_l6_guard_pages": {"passed": 96, "failed": 0},
        "lean_zpk_ref_cross_decode": {"passed_initial_48": 48, "passed_final_build_18": 18, "failed": 0},
        "smoke_oracle_l1_l3_l6": {"passed": 3, "mutations_each": 11, "failed": 0},
        "ecdsa_verified_reports": 9,
    },
    "official_referee_runs": {},
    "ab_relative_decode_speed": {},
}

for key, label, lvl in names:
    entry = {
        "label": label,
        "level": lvl,
        "report_file": data[key]["report_file"],
        "report_sha256": data[key]["report_sha256"],
        "candidate_sha256": data[key]["candidate_sha256"],
        "corpus_seal_sha256": data[key]["corpus_seal_sha256"],
        "duration_s": data[key]["duration_s"],
        "pass": data[key]["pass"],
        "silesia": data[key]["summary"]["silesia"],
        "holdout_sealed": data[key]["summary"]["holdout_sealed"],
    }
    summary_out["official_referee_runs"][key] = entry

# Compute A/B relative speed multipliers vs fresh A/B baselines
for corpus in ["silesia", "holdout_sealed"]:
    z3_med = data["ab_zstd_l3"]["summary"][corpus]["median_MB_s"]
    m6_med = data["ab_misa77_l6"]["summary"][corpus]["median_MB_s"]
    m11_med = data["ab_misa77_l11"]["summary"][corpus]["median_MB_s"]
    summary_out["ab_relative_decode_speed"][corpus] = {}
    for k in ["zpk1_turbo_l1", "zpk1_turbo_l3", "zpk1_turbo_l6"]:
        med = data[k]["summary"][corpus]["median_MB_s"]
        summary_out["ab_relative_decode_speed"][corpus][k] = {
            "median_MB_s": round(med, 3),
            "vs_ab_zstd_l3": round(med / z3_med, 3),
            "vs_ab_misa77_l6": round(med / m6_med, 3),
            "vs_ab_misa77_l11": round(med / m11_med, 3),
        }

with open(os.path.join(DIR, "summary.json"), "w") as f:
    json.dump(summary_out, f, indent=2)
print("\nWrote summary.json successfully!")

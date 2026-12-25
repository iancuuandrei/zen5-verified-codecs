import json, glob, os
for f in sorted(glob.glob("/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/tmp/dev_silesia_*.json")):
    d = json.load(open(f))
    s = d["summary"]["silesia"]
    dur = d["finished_unix"] - d["started_unix"]
    print(f"{os.path.basename(f):30s} dur={dur:5d}s  ratio={s['ratio']:.4f}x  comp={s['compressed_bytes']:10d}  med={s['median_MB_s']:7.1f}  max={s['max_MB_s']:7.1f}")

import json
d = json.load(open("/mnt/d/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon_zpk1_turbo/reports/zpk1_turbo_l1.json"))
print("pass:", d.get("pass"), "error:", d.get("error"))
print("summary:", json.dumps(d.get("summary"), indent=2))
for f in d.get("files", []):
    for m in f.get("mutations", []):
        if not m.get("pass", True):
            print("FAILED MUT:", f["corpus"], f["file"], m)

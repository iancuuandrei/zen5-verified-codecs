#!/usr/bin/env python3
"""Finalize an already validated run. The digest printed here belongs in independent custody."""
import hashlib
from pathlib import Path
import os
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
manifest = Path("BENCH.sha256")
if manifest.exists():
    raise FileExistsError("Keep the original BENCH.sha256 and seal a new run separately")
sp.run([sys.executable, "-B", "verify.py"], check=True)
paths = set()
for pattern in ("*.py", "*.sh", "*.md", "*.json", "*.html", "*.csv", "evidence/*", "corpora/*.sha256",
                "corpora/silesia.zip", "corpora/sources/*", "referee/*.cpp", "referee/*.h", "referee/*.hpp",
                "referee/*.so", "referee/*.py", "referee/*.sh", "referee/*.md", "referee/*sha256.txt",
                "referee/referee", "referee/reports/*.json*", "third_party/misa77/build/misa",
                "third_party/misa77/build/libmisa77.a", "third_party/zstd/programs/zstd",
                "third_party/zstd/lib/libzstd.a", "third_party/lz4/programs/lz4", "third_party/lz4/lib/liblz4.a"):
    paths.update(p for p in Path(".").glob(pattern) if p.is_file())


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


lines = [f"{digest(p)}  {p.as_posix()}\n" for p in sorted(paths)]
with manifest.open("x") as f:
    f.writelines(lines)
print(f"{digest(manifest)}  BENCH.sha256")

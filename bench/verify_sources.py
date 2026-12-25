#!/usr/bin/env python3
"""Verify the 12 Silesia members against a separately archived mirror, and smoke-test CLIs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
TMP = ROOT / "tmp"
TMP.mkdir(exist_ok=True)
os.environ["TMPDIR"] = str(TMP)
MIRROR = TMP / "mirror"
REV = "3f3fa2cdbbb3795c903b74e774acb309e1360337"
URL = "https://github.com/MiloszKrajewski/SilesiaCorpus.git"


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


if not MIRROR.is_dir():
    sp.run(["git", "init", "-q", MIRROR], check=True)
    sp.run(["git", "-C", MIRROR, "fetch", "--depth=1", URL, REV], check=True)
    sp.run(["git", "-C", MIRROR, "checkout", "--detach", REV], check=True)
check(sp.check_output(["git", "-C", MIRROR, "rev-parse", "HEAD"], text=True).strip() == REV,
      "unexpected mirror checkout")
mirror_files = {}
with zipfile.ZipFile("corpora/silesia.zip") as official:
    check(len(official.namelist()) == 12, "Silesia file count")
    for p in sorted(Path("corpora/silesia").iterdir()):
        z = MIRROR / (p.name+".zip")
        with zipfile.ZipFile(z) as mirror:
            d = sha(p.read_bytes())
            check(sha(official.read(p.name)) == sha(mirror.read(p.name)) == d, p)
            mirror_files[p.name] = dict(sha256=d, bytes=p.stat().st_size, mirror_zip_sha256=sha(z.read_bytes()))
check(len(mirror_files) == 12, "mirror file count")
print("Official ZIP, extracted Silesia and mirror agree for all 12 files")
checks = []
with tempfile.TemporaryDirectory(dir=TMP) as out:
    source, packed, decoded = [Path(out)/name for name in ("input", "packed", "decoded")]
    source.write_bytes(Path("corpora/silesia/dickens").read_bytes()[:262144])
    misa = "third_party/misa77/build/misa"
    zstd = "third_party/zstd/programs/zstd"
    lz4 = "third_party/lz4/programs/lz4"
    for exe, levels in [(misa,[1,3,6,11,13]), (zstd,[1,3,11,19]), (lz4,[1,9])]:
        for level in levels:
            if exe == misa:
                enc = [exe, "compress", "-f", "-l", str(level), "-o", packed, source]
                dec = [exe, "decompress", "-f", "-o", decoded, packed]
            elif exe == zstd:
                opts = [exe, "--single-thread", "--no-asyncio", "-q", "-f"]
                enc = opts + [f"-{level}", "-o", packed, source]
                dec = opts + ["-d", "-o", decoded, packed]
            else:
                opts = [exe, "--single-thread", "-q", "-f"]
                enc = opts + [f"-{level}", source, packed]
                dec = opts + ["-d", packed, decoded]
            sp.run(enc, check=True)
            sp.run(dec, check=True)
            check(source.read_bytes() == decoded.read_bytes(), (exe, level))
            checks.append(dict(cli=exe, level=level, input_sha256=sha(source.read_bytes()),
                               decoded_sha256=sha(decoded.read_bytes()), cli_sha256=sha(Path(exe).read_bytes())))
            print(exe, level, "OK")
report = dict(official="https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip",
              official_sha256=sha(Path("corpora/silesia.zip").read_bytes()),
              mirror=URL, mirror_rev=REV, files=mirror_files, smoke_input="dickens[:262144]", cli_checks=checks)
Path("sources_verified.json").write_text(json.dumps(report, indent=2)+"\n")

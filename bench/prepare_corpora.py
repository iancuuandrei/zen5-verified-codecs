#!/usr/bin/env python3
"""Regenerate the two corpus directories. Existing seals are immutable."""
import hashlib
import struct
import subprocess
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "corpora"
SOURCES = ROOT / "sources"
SOURCES.mkdir(exist_ok=True, parents=True)
SILESIA = ROOT / "silesia"
HOLDOUT = ROOT / "holdout_sealed"
for folder in (SILESIA, HOLDOUT):
    folder.mkdir(exist_ok=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source(url, expected, base=SOURCES):
    path = base / url.rsplit('/', 1)[-1]
    if not path.exists():
        subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", str(path), url], check=True)
    if digest(path.read_bytes()) != expected:
        raise ValueError(f"source hash mismatch: {path}")
    return path


def put(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"refusing to overwrite {path}")
    else:
        path.write_bytes(data)


def seal(folder, data):
    if set(x.name for x in folder.iterdir()) - data.keys():
        raise ValueError(f"unexpected files in {folder}")
    manifest = "".join(f"{digest(blob)}  {name}\n" for name, blob in sorted(data.items())).encode()
    put(folder.with_suffix(".sha256"), manifest)
    for name, blob in data.items():
        put(folder / name, blob)
    print(folder.name, len(data), sum(map(len, data.values())), digest(manifest))
    return digest(manifest), {digest(blob) for blob in data.values()}


z = source("https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip",
           "0626e25f45c0ffb5dc801f13b7c82a3b75743ba07e3a71835a41e3d9f63c77af", ROOT)
names = "dickens mozilla mr nci ooffice osdb reymont samba sao webster x-ray xml".split()
with zipfile.ZipFile(z) as archive:
    if sorted(archive.namelist()) != names:
        raise ValueError("unexpected Silesia members")
    s_hash, originals = seal(SILESIA, {name: archive.read(name) for name in names})

sqlite = "https://www.sqlite.org/2025/sqlite-"
src = source(sqlite + "amalgamation-3500400.zip",
             "1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032")
elf = source(sqlite + "tools-linux-x64-3500400.zip",
             "2c61fe3f6bfcf4ab0cad6c4edf1fa1cae93bbb816b744bef52a4bdde5bf7bf38")
geo = source("https://raw.githubusercontent.com/datasets/geo-countries/"
             "393022911bdf58ce60a6a7869d9012766b6b6d66/data/countries.geojson",
             "392a03db8aa3ba82c105852655620129b11182b95dfc34ef046827ea7d0e5b8c")

# Platform-independent pseudorandom bytes. Keep the holdout independent of codec builds.
noise = hashlib.shake_256(b"wave-one/holdout/1").digest(5 << 20)
records, telemetry, frames = bytearray(), bytearray(), bytearray()
for i in range(60000):
    a, b, c, d = noise[i*4:i*4+4]
    records.extend(('{"time":%d,"station":"%03d","status":%d,"metrics":[%d,%d,%d]}\n' %
                    (1728000000 + i // 100, i % 100, a % 13, 4096+b, c, d)).encode())
for i in range(320000):
    a, b = noise[300000+i*2:300002+i*2]
    telemetry.extend(struct.pack("<IHHii", i*10, i % 4096, a % 7, (i >> 7)+b, (i % 2700)*4+a))
for y in range(2048):
    for x in range(2048):
        frames.append(((x >> 3) + (y >> 2) + (x*y >> 15) + noise[1048576+y*2048+x] % 5) & 255)
with zipfile.ZipFile(src) as c, zipfile.ZipFile(elf) as e:
    h_hash, hidden = seal(HOLDOUT, {
        "sqlite.c": c.read("sqlite-amalgamation-3500400/sqlite3.c"),
        "sqlite.elf": e.read("sqlite3"),
        "world.geojson": geo.read_bytes(),
        "events.ndjson": records, "sensors.bin": telemetry, "raster.u8": frames,
        "noise.bin": hashlib.shake_256(b"wave-one/incompressible/1").digest(3 << 20)
    })
if originals & hidden:
    raise ValueError("corpus overlap")
put(ROOT / "seals.sha256", f"{s_hash}  silesia.sha256\n{h_hash}  holdout_sealed.sha256\n".encode())

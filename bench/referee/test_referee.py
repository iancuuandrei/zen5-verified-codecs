#!/usr/bin/env python3
"""Integration checks with a deliberately faulty copy codec and signed records."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
TMP = ROOT / "tmp"
TMP.mkdir(exist_ok=True)
os.environ["TMPDIR"] = str(TMP)
CPU = os.environ.get("TEST_CPU", "0")

FIXTURE = r"""
#include "codec.h"
#include <cstring>
#include <csignal>
#include <unistd.h>
#include <cstdlib>
size_t codec_encode(const uint8_t *s,size_t n,uint8_t *o,size_t cap,int){
    if(n>cap) return 0;
    memcpy(o,s,n);
    return n;
}
size_t codec_decode(const uint8_t *s,size_t n,uint8_t *o,size_t cap){
    const char *fault=getenv("FAULT");
    if(n!=cap) {
        if(fault && !n) {
            if(!strcmp(fault,"crash")) raise(SIGABRT);
            if(!strcmp(fault,"hang")) sleep(5);
            if(!strcmp(fault,"oversize")) return cap+1;
            if(!strcmp(fault,"prefix")) o[-1]=0;
            if(!strcmp(fault,"diverge")) { o[0]=42; return 1; }
        }
        return 0;
    }
    memcpy(o,s,n);
    if(fault && !strcmp(fault,"wrong")) o[n-1]^=1;
    return n;
}
"""


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def signature(path):
    return sp.run(["openssl", "dgst", "-sha256", "-verify", path+".pub.pem", "-signature",
                   path+".sig", path], capture_output=True).returncode == 0


with tempfile.TemporaryDirectory(dir=TMP) as d:
    d = Path(d)
    source = d / "fixture.cpp"
    source.write_text(FIXTURE)
    lib = str(d / "fixture.so")
    sp.run(["g++", "-std=c++20", "-shared", "-fPIC", "-Ireferee", source, "-o", lib], check=True)

    def invoke(tag, fault="", oracle=None, exe="referee/referee", expected=0):
        report = str(d / (tag+".json"))
        args = [exe, "--suite", "smoke", "--cpu", CPU, "--passes", "3", "--timeout-ms", "500",
                "--lib", lib, "--report", report]
        if oracle:
            args += ["--oracle", oracle]
        p = sp.run(args, capture_output=True, timeout=30, env={**os.environ, "FAULT": fault})
        require(p.returncode == expected, (tag, p.returncode, p.stderr))
        if expected == 2:
            require(not Path(report).exists(), "unexpected report")
            return
        data = json.loads(Path(report).read_text())
        require(signature(report) and data["pass"] == (expected == 0), tag)
        require(hashlib.sha256(Path(report).read_bytes()).hexdigest() ==
                Path(report+".sha256").read_text().split()[0], tag)
        print(tag, "OK")
        return data

    base = invoke("clean", oracle=lib)
    require(base["summary"]["smoke"]["mutations"] == 11, "mutation count")
    for fault, status in [("crash","signal-6"), ("hang","timeout"), ("oversize","invalid-length"),
                          ("prefix","prefix-overwrite")]:
        result = invoke(fault, fault=fault, expected=1)
        require(result["files"][0]["mutations"][0]["status"] == status, fault)
    require("mismatch" in invoke("wrong", fault="wrong", expected=1)["error"], "output mismatch")
    # Independent reference ignores the injected divergence.
    other = d / "oracle.cpp"
    other.write_text(FIXTURE.replace('getenv("FAULT")', 'nullptr'))
    oracle = str(d / "oracle.so")
    sp.run(["g++", "-std=c++20", "-shared", "-fPIC", "-Ireferee", other, "-o", oracle], check=True)
    require(invoke("diverge", "diverge", oracle, expected=1)["summary"]["smoke"]["failed_cases"] == 1,
            "differential disagreement")
    clean = d / "clean.json"
    clean.write_bytes(clean.read_bytes()+b" ")
    require(not signature(str(clean)), "modified report passed")
    impostor = d / "referee"
    shutil.copy2("referee/referee", impostor)
    (d / "referee_sha256.txt").write_text("0"*64+"  referee\n")
    invoke("bad-self-hash", exe=str(impostor), expected=2)
    print("altered report and wrong self-hash rejected")

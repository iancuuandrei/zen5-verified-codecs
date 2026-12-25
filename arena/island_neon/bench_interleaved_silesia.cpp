// Clean interleaved A/B benchmark on Silesia (12 files) at CPU 0:
// Pre-encodes once (measures encode MB/s), then interleaves 5 decode passes across codecs
// so any thermal/power clock swing affects all codecs identically!
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <dlfcn.h>
#include <fstream>
#include <string>
#include <vector>
#include "codec.h"

static std::vector<uint8_t> rd(const std::string& p) {
    std::ifstream f(p, std::ios::binary);
    f.seekg(0, std::ios::end); size_t s = f.tellg(); f.seekg(0);
    std::vector<uint8_t> b(s); f.read((char*)b.data(), s); return b;
}

struct Entry {
    const char* name;
    const char* so;
    int level;
    void* lib = nullptr;
    decltype(&codec_encode) enc = nullptr;
    decltype(&codec_decode) dec = nullptr;
    std::vector<std::vector<uint8_t>> cmps;
    size_t tot_cmp = 0;
    double enc_ns = 0;
    std::vector<double> pass_ns;
};

int main() {
    const std::string dir = "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench/corpora/silesia/";
    const std::vector<std::string> names = {
        "dickens","samba","x-ray","xml"
    };
    std::vector<std::vector<uint8_t>> raws;
    size_t tot_raw = 0, max_raw = 0;
    for (const auto& n : names) {
        raws.push_back(rd(dir + n));
        tot_raw += raws.back().size();
        max_raw = std::max(max_raw, raws.back().size());
    }

    // Measure quick clock
    uint64_t x = 1;
    auto c0 = std::chrono::steady_clock::now();
    for (int i = 0; i < 10000000; ++i) {
        asm volatile("add $1,%0\n\tadd $1,%0\n\tadd $1,%0\n\tadd $1,%0\n\t"
                     "add $1,%0\n\tadd $1,%0\n\tadd $1,%0\n\tadd $1,%0\n\t" : "+r"(x));
    }
    auto c1 = std::chrono::steady_clock::now();
    double ghz = 80e6 / std::chrono::duration<double>(c1 - c0).count() / 1e9;
    std::printf("Interleaved A/B clock: %.2f GHz | 4-file Silesia subset total: %zu bytes\n", ghz, tot_raw);
    std::fflush(stdout);

    std::vector<Entry> entries = {
        {"NeonZ5-L1", "./neonz5_neon.so",              1},
        {"NeonZ5-L3", "./neonz5_neon.so",              3},
        {"NeonZ5-L6", "./neonz5_neon.so",              6},
        {"misa77-L3", "../../bench/referee/misa77.so", 3},
        {"misa77-L11","../../bench/referee/misa77.so", 11},
        {"zstd-L1",   "../../bench/referee/zstd.so",   1},
        {"zstd-L3",   "../../bench/referee/zstd.so",   3},
        {"zstd-L11",  "../../bench/referee/zstd.so",   11},
        {"lz4-L1",    "../../bench/referee/lz4.so",    1},
        {"lz4-L9",    "../../bench/referee/lz4.so",    9},
    };

    std::vector<uint8_t> out(max_raw);
    for (auto& e : entries) {
        e.lib = dlopen(e.so, RTLD_NOW | RTLD_LOCAL);
        e.enc = (decltype(&codec_encode))dlsym(e.lib, "codec_encode");
        e.dec = (decltype(&codec_decode))dlsym(e.lib, "codec_decode");
        e.cmps.resize(raws.size());
        for (size_t i = 0; i < raws.size(); ++i) {
            e.cmps[i].resize(raws[i].size() * 2 + 65536);
            auto t0 = std::chrono::steady_clock::now();
            size_t cl = e.enc(raws[i].data(), raws[i].size(), e.cmps[i].data(), e.cmps[i].size(), e.level);
            auto t1 = std::chrono::steady_clock::now();
            e.cmps[i].resize(cl);
            e.tot_cmp += cl;
            e.enc_ns += std::chrono::duration<double, std::nano>(t1 - t0).count();
        }
        // Warmup decode
        for (size_t i = 0; i < raws.size(); ++i) {
            volatile size_t r = e.dec(e.cmps[i].data(), e.cmps[i].size(), out.data(), raws[i].size());
            (void)r;
        }
    }

    // 5 interleaved decode passes across all codecs!
    constexpr int PASSES = 5;
    for (int p = 0; p < PASSES; ++p) {
        for (auto& e : entries) {
            double ns = 0;
            for (size_t i = 0; i < raws.size(); ++i) {
                auto t0 = std::chrono::steady_clock::now();
                volatile size_t r = e.dec(e.cmps[i].data(), e.cmps[i].size(), out.data(), raws[i].size());
                auto t1 = std::chrono::steady_clock::now();
                (void)r;
                ns += std::chrono::duration<double, std::nano>(t1 - t0).count();
            }
            e.pass_ns.push_back(ns);
        }
    }

    std::printf("%-12s %8s %10s %11s %11s %11s\n", "Codec", "Ratio", "Packed", "Enc MB/s", "Dec Med", "Dec Max");
    for (auto& e : entries) {
        std::vector<double> mbps;
        for (double ns : e.pass_ns) mbps.push_back(1000.0 * tot_raw / ns);
        std::sort(mbps.begin(), mbps.end());
        std::printf("%-12s %7.4fx %10zu %10.1f %10.1f %10.1f\n",
                    e.name, double(tot_raw)/e.tot_cmp, e.tot_cmp,
                    1000.0 * tot_raw / e.enc_ns, mbps[PASSES/2], mbps.back());
        dlclose(e.lib);
    }
    return 0;
}

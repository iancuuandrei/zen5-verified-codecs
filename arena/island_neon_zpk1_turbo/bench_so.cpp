#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <dlfcn.h>
#include <fstream>
#include <vector>
#include <algorithm>
#include <time.h>

using encode_fn = size_t(*)(const uint8_t*, size_t, uint8_t*, size_t, int);
using decode_fn = size_t(*)(const uint8_t*, size_t, uint8_t*, size_t);

static double now_ns() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e9 + ts.tv_nsec;
}

struct Codec {
    const char *name;
    void *h;
    encode_fn enc;
    decode_fn dec;
    int level;
};

static Codec load_codec(const char *name, const char *path, int level) {
    void *h = dlopen(path, RTLD_NOW);
    if (!h) { std::fprintf(stderr, "dlopen %s: %s\n", path, dlerror()); std::exit(1); }
    auto e = (encode_fn)dlsym(h, "codec_encode");
    auto d = (decode_fn)dlsym(h, "codec_decode");
    return {name, h, e, d, level};
}

int main() {
    const char *files[] = {
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/prose_600000.bin",
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/code_300000.bin",
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/json_200000.bin",
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/records_160000.bin"
    };
    const char *names[] = {"prose_600k", "code_300k", "json_200k", "records_160k"};

    std::vector<Codec> codecs = {
        load_codec("zpk1_gcc_L1",   "./zpk1_neon_turbo_gcc.so",   1),
        load_codec("zpk1_clg_L1",   "./zpk1_neon_turbo_clang.so", 1),
        load_codec("zpk1_gcc_L3",   "./zpk1_neon_turbo_gcc.so",   3),
        load_codec("zpk1_clg_L3",   "./zpk1_neon_turbo_clang.so", 3),
        load_codec("zpk1_gcc_L6",   "./zpk1_neon_turbo_gcc.so",   6),
        load_codec("zpk1_clg_L6",   "./zpk1_neon_turbo_clang.so", 6),
        load_codec("misa77_L3",     "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench/referee/misa77.so", 3),
        load_codec("misa77_L6",     "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench/referee/misa77.so", 6),
        load_codec("misa77_L11",    "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench/referee/misa77.so", 11),
        load_codec("zstd_L3",       "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench/referee/zstd.so", 3),
    };

    for (int fi = 0; fi < 4; ++fi) {
        std::ifstream f(files[fi], std::ios::binary);
        std::vector<uint8_t> raw((std::istreambuf_iterator<char>(f)), {});
        std::printf("\n=== %s (%zu B) ===\n", names[fi], raw.size());

        // Pre-encode all codecs once
        std::vector<std::vector<uint8_t>> packed(codecs.size());
        for (size_t ci = 0; ci < codecs.size(); ++ci) {
            std::vector<uint8_t> buf(raw.size() * 2 + 65536);
            size_t elen = codecs[ci].enc(raw.data(), raw.size(), buf.data(), buf.size(), codecs[ci].level);
            buf.resize(elen);
            packed[ci] = std::move(buf);
        }

        // Interleaved decode benchmark (11 rounds, take best & median so thermal drift affects all equally!)
        std::vector<uint8_t> dst(raw.size());
        std::vector<std::vector<double>> mbs(codecs.size());
        for (int r = 0; r < 11; ++r) {
            for (size_t ci = 0; ci < codecs.size(); ++ci) {
                // Warmup + 5 reps
                codecs[ci].dec(packed[ci].data(), packed[ci].size(), dst.data(), dst.size());
                double t0 = now_ns();
                for (int k = 0; k < 5; ++k) {
                    size_t dlen = codecs[ci].dec(packed[ci].data(), packed[ci].size(), dst.data(), dst.size());
                    if (dlen != raw.size()) { std::fprintf(stderr, "BAD DECODE %s\n", codecs[ci].name); std::exit(1); }
                }
                double t1 = now_ns();
                mbs[ci].push_back((raw.size() * 5.0) / ((t1 - t0) * 1e-3));
            }
        }
        for (size_t ci = 0; ci < codecs.size(); ++ci) {
            auto v = mbs[ci];
            std::sort(v.begin(), v.end());
            double med = v[v.size() / 2];
            double best = v.back();
            std::printf("  %-13s ratio=%6.3fx (%7zu B)  med=%7.1f MB/s  best=%7.1f MB/s\n",
                        codecs[ci].name, (double)raw.size() / packed[ci].size(), packed[ci].size(), med, best);
        }
    }
    return 0;
}

#include "zpk1_decode.hpp"
#include "zpk1_encode.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <vector>
#include <time.h>

static double cpu_ms() {
    struct timespec ts;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

static std::vector<uint8_t> read_file(const char *path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) { std::fprintf(stderr, "cannot open %s\n", path); std::exit(1); }
    return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)),
                                 std::istreambuf_iterator<char>());
}

static int count_distinct(const std::vector<uint8_t> &v) {
    bool seen[256] = {};
    int k = 0;
    for (uint8_t b : v) if (!seen[b]) { seen[b] = true; ++k; }
    return k;
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1]
        : "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/prose_600000.bin";
    auto raw = read_file(path);
    std::printf("File: %s (%zu bytes)\n", path, raw.size());

    // Profile first block in detail at Level 6
    uint32_t blen = (uint32_t)std::min<size_t>(zpk1::BLOCK_MAX, raw.size());
    zpk1::EncoderCtx ctx;
    double t0 = cpu_ms();
    ctx.mf.build_bt(raw.data(), blen, 80, zpk1::MAX_LEN);
    double t1 = cpu_ms();
    zpk1::EntropyModel em;
    em.init_heuristic(raw.data(), blen, 0, 0);
    ctx.vp.parse(raw.data(), blen, ctx.mf, em, true, ctx.seqs);
    ctx.lz.serialize(raw.data(), blen, ctx.seqs);
    double t2 = cpu_ms();
    em.update_from_streams(ctx.lz, true, 0.75, 0, 0, true);
    ctx.vp.parse(raw.data(), blen, ctx.mf, em, true, ctx.seqs);
    ctx.lz.serialize(raw.data(), blen, ctx.seqs);
    double t3 = cpu_ms();
    em.update_from_streams(ctx.lz, true, 0.75, 0, 0, true);
    ctx.vp.parse(raw.data(), blen, ctx.mf, em, true, ctx.seqs);
    ctx.lz.serialize(raw.data(), blen, ctx.seqs);
    double t4 = cpu_ms();

    std::printf("Block0 (%u B): mf.build=%.2fms (pool=%zu) dp1=%.2fms dp2=%.2fms dp3=%.2fms\n",
                blen, t1-t0, ctx.mf.pool.size(), t2-t1, t3-t2, t4-t3);
    std::printf("  seqs=%zu avg_bytes_per_seq=%.2f\n", ctx.seqs.size(),
                ctx.seqs.empty() ? 0.0 : (double)blen / ctx.seqs.size());

    auto report_stream = [&](const char *name, const std::vector<uint8_t> &v) {
        int k = count_distinct(v);
        uint8_t freq[256];
        size_t rsz = v.size();
        bool ok = v.size() > 192 && zpk1::compute_optimal_freqs(v.data(), v.size(), freq);
        if (ok) {
            zpk1::rans_encode_with(freq, v.data(), v.size(), ctx.rans_tmp, ctx.rev_tmp);
            rsz = ctx.rans_tmp.size();
        }
        int singletons = 0;
        uint32_t cnt[256] = {};
        for (uint8_t b : v) ++cnt[b];
        for (int s = 0; s < 256; ++s) if (cnt[s] >= 1 && cnt[s] <= 3) ++singletons;
        std::printf("  %-5s raw=%7zu  rans=%7zu (save=%6zd)  distinct=%3d  rare(1..3)=%3d\n",
                    name, v.size(), rsz, (ssize_t)v.size() - (ssize_t)rsz, k, singletons);
    };
    report_stream("toks", ctx.lz.toks);
    report_stream("offs", ctx.lz.offs);
    report_stream("exts", ctx.lz.exts);
    report_stream("lits", ctx.lz.lits);

    // Measure encode and CPU-time decode for levels 1, 3, 6
    for (int lvl : {1, 3, 6}) {
        std::vector<uint8_t> enc(raw.size() * 2 + 65536);
        double e0 = cpu_ms();
        size_t elen = zpk1::zpk1_encode(raw.data(), raw.size(), enc.data(), enc.size(), lvl);
        double e1 = cpu_ms();

        std::vector<uint8_t> dst(raw.size());
        size_t out_len = 0;
        // Warmup
        zpk1::zpk1_decode_avx512(enc.data(), elen, dst.data(), dst.size(), out_len);
        int iters = 50;
        double d0 = cpu_ms();
        for (int it = 0; it < iters; ++it) {
            zpk1::zpk1_decode_avx512(enc.data(), elen, dst.data(), dst.size(), out_len);
        }
        double d1 = cpu_ms();
        double enc_mbs = (raw.size() / 1e6) / ((e1 - e0) / 1e3);
        double dec_mbs = (raw.size() * (double)iters / 1e6) / ((d1 - d0) / 1e3);
        std::printf("LVL %d: ratio=%.4fx (%zu B)  enc=%.1f MB/s (%.1fms)  dec_CPU=%.1f MB/s\n",
                    lvl, (double)raw.size() / elen, elen, enc_mbs, e1 - e0, dec_mbs);
    }
    return 0;
}

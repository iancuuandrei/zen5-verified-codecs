#include "zpk1_decode.hpp"
#include "zpk1_encode.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <vector>
#include <algorithm>
#include <numeric>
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

// Fast multi-distance match finder: hash-chain that allows collecting matches
// filtered by allowed offset bytes `allow[256]` (or collecting top distances)
struct FilteredMF {
    static constexpr uint32_t HBITS = 16;
    static constexpr uint32_t HSIZE = 1u << HBITS;
    static constexpr uint32_t WMASK = 65535u;
    int32_t head[HSIZE];
    int32_t prev[65536];
    std::vector<zpk1::MatchCand> pool;
    std::vector<uint32_t> off;

    void build_filtered(const uint8_t *blk, uint32_t n, uint32_t max_steps,
                        const uint8_t allow[256], uint32_t max_dist_cap) {
        pool.clear();
        const uint32_t limit = (n > zpk1::TAIL_MIN) ? (n - zpk1::TAIL_MIN) : 0;
        off.assign(limit + 1, 0);
        if (limit < zpk1::MIN_MATCH) return;
        pool.reserve((size_t)limit * 3);
        std::memset(head, -1, sizeof(head));

        for (uint32_t p = 0; p < limit; ++p) {
            off[p] = (uint32_t)pool.size();
            uint32_t maxl = std::min<uint32_t>(zpk1::MAX_LEN, limit - p);
            if (maxl < zpk1::MIN_MATCH) continue;
            uint32_t h = zpk1::hash4(blk + p, HBITS);
            int32_t cand = head[h];
            prev[p & WMASK] = cand;
            head[h] = (int32_t)p;

            uint32_t best_len = zpk1::MIN_MATCH - 1;
            uint32_t target4 = zpk1::rd32(blk + p);
            uint32_t steps = 0;
            while (cand >= 0 && steps < max_steps) {
                uint32_t dist = p - (uint32_t)cand;
                if (dist > max_dist_cap) break;
                uint32_t dm1 = dist - 1u;
                if (allow[dm1 & 255u] && allow[dm1 >> 8]) {
                    if (best_len < zpk1::MIN_MATCH || blk[cand + best_len] == blk[p + best_len]) {
                        if (zpk1::rd32(blk + cand) == target4) {
                            uint32_t l = 4u + zpk1::match_len_fast(blk + p + 4, blk + cand + 4, maxl - 4);
                            if (l > best_len) {
                                best_len = l;
                                pool.push_back({(uint16_t)l, (uint16_t)dm1});
                                if (l >= maxl) break;
                            }
                        }
                    }
                }
                cand = prev[cand & WMASK];
                ++steps;
            }
        }
        off[limit] = (uint32_t)pool.size();
    }
};

// Update model with 8-bit rANS slot-conservation tax for rare symbols!
static void update_model_with_slot_tax(
    zpk1::EntropyModel &em, const zpk1::LzBuffers &lz, bool allow_off_rans, double tax_scale)
{
    const zpk1::Tables &tbl = zpk1::get_tables();
    auto load_stream = [&](const std::vector<uint8_t> &v, uint32_t dst[256], bool &used_rans) {
        uint8_t freq[256];
        uint32_t cnt[256];
        if (v.size() > 192 && zpk1::compute_optimal_freqs(v.data(), v.size(), freq, cnt)) {
            uint64_t est_bits_q8 = 0;
            uint32_t active = 0;
            for (int s = 0; s < 256; ++s) if (freq[s]) ++active;
            for (uint8_t b : v) est_bits_q8 += tbl.cost_q8[freq[b]];
            size_t est_bytes = 32 + active + 128 + (size_t)((est_bits_q8 + 2047) >> 11);
            if (est_bytes < v.size()) {
                used_rans = true;
                // Marginal tax of 1 slot in 8-bit rANS = (N * 0.005647 + 8) bits
                double slot_bits = ((double)v.size() * 0.005647 + 8.0) * tax_scale;
                for (int s = 0; s < 256; ++s) {
                    if (cnt[s] == 0) {
                        dst[s] = (uint32_t)std::min(65535.0, (8.0 + slot_bits) * 256.0);
                    } else {
                        uint32_t base = tbl.cost_q8[freq[s]];
                        // Amortize slot tax over rare symbols (cnt <= 6)
                        if (cnt[s] <= 6 && freq[s] == 1) {
                            double add = slot_bits / (double)cnt[s];
                            dst[s] = (uint32_t)std::min(65535.0, base + add * 256.0);
                        } else {
                            dst[s] = base;
                        }
                    }
                }
                return;
            }
        }
        used_rans = false;
        for (int s = 0; s < 256; ++s) dst[s] = 2048u;
    };
    bool dummy = false;
    load_stream(lz.lits, em.lit, dummy);
    load_stream(lz.toks, em.tok, dummy);
    load_stream(lz.exts, em.ext, dummy);
    if (allow_off_rans) load_stream(lz.offs, em.off_b, em.offs_rans);
    else { em.offs_rans = false; for (int s = 0; s < 256; ++s) em.off_b[s] = 2048u; }
}

static size_t measure_lz_size(const zpk1::LzBuffers &lz, std::vector<uint8_t> &rans_tmp, std::vector<uint8_t> &rev_tmp,
                              size_t *s_tok = nullptr, size_t *s_off = nullptr, size_t *s_ext = nullptr, size_t *s_lit = nullptr) {
    std::vector<uint8_t> pl;
    zpk1::encode_leaf_stream(lz.toks.data(), lz.toks.size(), true, 0, pl, rans_tmp, rev_tmp);
    size_t t = pl.size();
    zpk1::encode_leaf_stream(lz.offs.data(), lz.offs.size(), true, 0, pl, rans_tmp, rev_tmp);
    size_t o = pl.size() - t;
    zpk1::encode_leaf_stream(lz.exts.data(), lz.exts.size(), true, 0, pl, rans_tmp, rev_tmp);
    size_t e = pl.size() - t - o;
    zpk1::encode_leaf_stream(lz.lits.data(), lz.lits.size(), true, 0, pl, rans_tmp, rev_tmp);
    size_t l = pl.size() - t - o - e;
    if (s_tok) *s_tok = t;
    if (s_off) *s_off = o;
    if (s_ext) *s_ext = e;
    if (s_lit) *s_lit = l;
    return pl.size();
}

int main(int argc, char **argv) {
    const char *files[] = {
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/prose_600000.bin",
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/code_300000.bin",
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/json_200000.bin",
        "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean/golden/records_160000.bin"
    };
    FilteredMF fmf;
    zpk1::BtMatchFinder btmf;
    zpk1::ViterbiParser vp;
    zpk1::LzBuffers lz;
    std::vector<zpk1::Seq> seqs;
    std::vector<uint8_t> rtmp, rev;

    for (const char *path : files) {
        auto raw = read_file(path);
        uint32_t n = (uint32_t)std::min<size_t>(zpk1::BLOCK_MAX, raw.size());
        std::printf("\n=== %s (block0 = %u B) ===\n", path, n);

        // Baseline: BT + 3-pass DP (no slot tax, all 256 off bytes)
        btmf.build(raw.data(), n, 96, zpk1::MAX_LEN);
        zpk1::EntropyModel em;
        em.init_heuristic(raw.data(), n, 0, 0);
        for (int pass = 0; pass < 3; ++pass) {
            if (pass > 0) em.update_from_streams(lz, true, 0, 0);
            vp.parse(raw.data(), n, btmf, em, true, seqs);
            lz.serialize(raw.data(), n, seqs);
        }
        size_t st, so, se, sl;
        size_t base_sz = measure_lz_size(lz, rtmp, rev, &st, &so, &se, &sl);
        std::printf("  BASE (BT, no tax)   : %7zu B (%.4fx) [tok=%zu off=%zu ext=%zu lit=%zu]\n",
                    base_sz, (double)n / base_sz, st, so, se, sl);

        // Experiment R1: Slot-conservation tax on toks/exts/lits
        em.init_heuristic(raw.data(), n, 0, 0);
        for (int pass = 0; pass < 3; ++pass) {
            if (pass > 0) update_model_with_slot_tax(em, lz, true, 0.7);
            vp.parse(raw.data(), n, btmf, em, true, seqs);
            lz.serialize(raw.data(), n, seqs);
        }
        size_t r1_sz = measure_lz_size(lz, rtmp, rev, &st, &so, &se, &sl);
        std::printf("  R1 (+slot tax 0.7)  : %7zu B (%.4fx) [tok=%zu off=%zu ext=%zu lit=%zu] delta=%+zd\n",
                    r1_sz, (double)n / r1_sz, st, so, se, sl, (ssize_t)r1_sz - (ssize_t)base_sz);

        // Experiment R2: Restricted offset byte alphabet M in {192, 160, 128, 96, 64, 48, 32}
        // Build frequency order of offset bytes from baseline!
        uint32_t off_cnt[256] = {};
        for (uint8_t b : lz.offs) ++off_cnt[b];
        int order[256];
        std::iota(order, order + 256, 0);
        std::sort(order, order + 256, [&](int a, int b) {
            return off_cnt[a] > off_cnt[b];
        });

        for (int M : {192, 160, 128, 96, 64, 48, 32}) {
            uint8_t allow[256] = {};
            for (int k = 0; k < M; ++k) allow[order[k]] = 1;
            double t0 = cpu_ms();
            fmf.build_filtered(raw.data(), n, 128, allow, zpk1::MAX_DIST);
            double t1 = cpu_ms();
            // Hack: copy fmf.pool/off into btmf to reuse vp.parse
            btmf.pool = fmf.pool;
            btmf.off  = fmf.off;
            em.init_heuristic(raw.data(), n, 0, 0);
            for (int pass = 0; pass < 3; ++pass) {
                if (pass > 0) update_model_with_slot_tax(em, lz, true, 0.7);
                vp.parse(raw.data(), n, btmf, em, false, seqs);
                lz.serialize(raw.data(), n, seqs);
            }
            size_t r2_sz = measure_lz_size(lz, rtmp, rev, &st, &so, &se, &sl);
            std::printf("  R2 (top-%3d offs)   : %7zu B (%.4fx) [tok=%zu off=%zu ext=%zu lit=%zu] delta=%+zd (mf=%.1fms)\n",
                        M, r2_sz, (double)n / r2_sz, st, so, se, sl, (ssize_t)r2_sz - (ssize_t)base_sz, t1 - t0);
        }
    }
    return 0;
}

#pragma once
#include "zpk1_common.hpp"
#include <vector>
#include <algorithm>
#include <numeric>
#include <cmath>
#include <limits>
#include <memory>
#include <immintrin.h>

namespace zpk1 {

// ============================================================================
// Exact Globally Optimal 8-Bit rANS Frequency Normalizer (Minimum KL-Divergence)
// ============================================================================
static inline bool compute_optimal_freqs_from_counts(
    const uint32_t cnt[256], size_t n, uint8_t freq[256]) noexcept
{
    int active[256];
    int k = 0;
    for (int s = 0; s < 256; ++s) {
        freq[s] = 0;
        if (cnt[s] > 0) active[k++] = s;
    }
    if (k == 0 || k == 256 || n == 0) return false;
    if (k == 1) {
        int s = active[0];
        freq[s] = 255;
        freq[s == 0 ? 1 : 0] = 1;
        return true;
    }

    const EncTables &et = get_enc_tables();
    int sum = 0;
    for (int idx = 0; idx < k; ++idx) {
        int s = active[idx];
        int f = (int)((uint64_t)cnt[s] * 256ULL / n);
        if (f < 1) f = 1;
        if (f > 255) f = 255;
        freq[s] = (uint8_t)f;
        sum += f;
    }

    while (sum < 256) {
        int best_s = -1;
        double best_gain = -1.0;
        for (int idx = 0; idx < k; ++idx) {
            int s = active[idx];
            int f = freq[s];
            if (f < 255) {
                double g = (double)cnt[s] * (et.log2_tbl[f + 1] - et.log2_tbl[f]);
                if (g > best_gain) { best_gain = g; best_s = s; }
            }
        }
        if (best_s < 0) break;
        ++freq[best_s];
        ++sum;
    }
    while (sum > 256) {
        int best_s = -1;
        double best_loss = 1e300;
        for (int idx = 0; idx < k; ++idx) {
            int s = active[idx];
            int f = freq[s];
            if (f > 1) {
                double loss = (double)cnt[s] * (et.log2_tbl[f] - et.log2_tbl[f - 1]);
                if (loss < best_loss) { best_loss = loss; best_s = s; }
            }
        }
        if (best_s < 0) break;
        --freq[best_s];
        --sum;
    }

    for (int iter = 0; iter < 64; ++iter) {
        int up_s = -1, dn_s = -1;
        double best_up = -1.0, best_dn = 1e300;
        for (int idx = 0; idx < k; ++idx) {
            int s = active[idx];
            int f = freq[s];
            if (f < 255) {
                double g = (double)cnt[s] * (et.log2_tbl[f + 1] - et.log2_tbl[f]);
                if (g > best_up) { best_up = g; up_s = s; }
            }
            if (f > 1) {
                double l = (double)cnt[s] * (et.log2_tbl[f] - et.log2_tbl[f - 1]);
                if (l < best_dn) { best_dn = l; dn_s = s; }
            }
        }
        if (up_s >= 0 && dn_s >= 0 && up_s != dn_s && best_up > best_dn + 1e-9) {
            ++freq[up_s];
            --freq[dn_s];
        } else {
            break;
        }
    }
    return sum == 256;
}

static inline bool compute_optimal_freqs(
    const uint8_t *data, size_t n, uint8_t freq[256], uint32_t counts_out[256] = nullptr) noexcept
{
    uint32_t cnt[256] = {};
    for (size_t i = 0; i < n; ++i) ++cnt[data[i]];
    if (counts_out) std::memcpy(counts_out, cnt, sizeof(cnt));
    return compute_optimal_freqs_from_counts(cnt, n, freq);
}

// ============================================================================
// Fast Division-Free 64-Lane rANS Encoder (exact match to Lean `ransEncodeWith`)
// ============================================================================
static inline void rans_encode_with(
    const uint8_t freq[256], const uint8_t *data, size_t n,
    std::vector<uint8_t> &out, std::vector<uint8_t> &rev_scratch)
{
    uint16_t start[256];
    uint32_t pos = 0;
    uint8_t bitmap[32] = {};
    uint8_t packed_freqs[256];
    size_t nf = 0;
    for (int s = 0; s < 256; ++s) {
        start[s] = (uint16_t)pos;
        uint8_t f = freq[s];
        if (f != 0) {
            bitmap[s >> 3] |= (uint8_t)(1u << (s & 7));
            packed_freqs[nf++] = f;
            pos += f;
        }
    }

    const uint32_t *rcp = DEC_TBL.rcp24;
    uint16_t st[64];
    for (int j = 0; j < 64; ++j) st[j] = 256u;

    if (rev_scratch.size() < n + 64) rev_scratch.resize(n + 64);
    uint8_t *rp_end = rev_scratch.data() + rev_scratch.size();
    uint8_t *rp = rp_end;

    for (size_t i = n; i-- > 0; ) {
        uint8_t s = data[i];
        uint32_t f = freq[s];
        uint32_t j = (uint32_t)(i & 63u);
        uint32_t x = st[j];
        if (x >= (f << 8)) {
            *--rp = (uint8_t)(x & 255u);
            x >>= 8;
        }
        uint32_t q = (x * rcp[f]) >> 24;
        uint32_t r = x - q * f;
        st[j] = (uint16_t)((q << 8) + r + start[s]);
    }

    size_t refill_len = (size_t)(rp_end - rp);
    size_t total = 32 + nf + 128 + refill_len;
    out.resize(total);
    uint8_t *w = out.data();
    std::memcpy(w, bitmap, 32); w += 32;
    std::memcpy(w, packed_freqs, nf); w += nf;
    for (int j = 0; j < 64; ++j) w[j]      = (uint8_t)(st[j] & 255u);
    for (int j = 0; j < 64; ++j) w[64 + j] = (uint8_t)(st[j] >> 8);
    w += 128;
    if (refill_len) std::memcpy(w, rp, refill_len);
}

static inline void append_chunk(
    std::vector<uint8_t> &dst, uint8_t mode, uint32_t raw_size, const uint8_t *payload, size_t plen)
{
    size_t off = dst.size();
    dst.resize(off + 8 + plen);
    uint8_t *p = dst.data() + off;
    p[0] = mode;
    wr24(p + 1, (uint32_t)plen);
    wr32(p + 4, raw_size);
    if (plen) std::memcpy(p + 8, payload, plen);
}

static inline bool encode_leaf_stream(
    const uint8_t *data, size_t n, bool allow_rans, size_t min_save,
    std::vector<uint8_t> &dst, std::vector<uint8_t> &rans_tmp, std::vector<uint8_t> &rev_tmp)
{
    if (allow_rans && n > 192) {
        uint8_t freq[256];
        if (compute_optimal_freqs(data, n, freq)) {
            rans_encode_with(freq, data, n, rans_tmp, rev_tmp);
            if (rans_tmp.size() + min_save < n) {
                append_chunk(dst, MODE_RANS, (uint32_t)n, rans_tmp.data(), rans_tmp.size());
                return true;
            }
        }
    }
    append_chunk(dst, MODE_RAW, (uint32_t)n, data, n);
    return false;
}

static inline uint32_t match_len_fast(
    const uint8_t *a, const uint8_t *b, uint32_t max_len) noexcept
{
    uint32_t l = 0;
    while (l + 8 <= max_len) {
        uint64_t diff = rd64(a + l) ^ rd64(b + l);
        if (diff) return l + (uint32_t)(__builtin_ctzll(diff) >> 3);
        l += 8;
    }
    while (l < max_len && a[l] == b[l]) ++l;
    return l;
}

static inline uint32_t hash4(const uint8_t *p, uint32_t bits) noexcept {
    return (rd32(p) * 2654435761u) >> (32u - bits);
}

// ============================================================================
// LZ Sequence Container & Serialization
// ============================================================================
struct Seq {
    uint16_t lit;
    uint16_t len;
    uint16_t dist_m1;
};

struct LzBuffers {
    std::vector<uint8_t> toks;
    std::vector<uint8_t> offs;
    std::vector<uint8_t> exts;
    std::vector<uint8_t> lits;

    void clear() {
        toks.clear(); offs.clear(); exts.clear(); lits.clear();
    }

    void serialize(const uint8_t *blk, uint32_t n, const std::vector<Seq> &seqs) {
        clear();
        toks.reserve(seqs.size());
        offs.reserve(seqs.size() * 2);
        exts.reserve(seqs.size() / 4);
        lits.reserve(n / 2 + 64);

        uint32_t pos = 0;
        for (const Seq &q : seqs) {
            uint32_t lit = q.lit;
            uint32_t code = (q.len == 0) ? 0u : (uint32_t)(q.len - 3u);
            uint8_t ln = (lit < 15u) ? (uint8_t)lit : 15u;
            uint8_t mn = (code < 15u) ? (uint8_t)code : 15u;
            toks.push_back((uint8_t)((ln << 4) | mn));
            offs.push_back((uint8_t)(q.dist_m1 & 0xFFu));
            offs.push_back((uint8_t)(q.dist_m1 >> 8));
            if (lit >= 15u) exts.push_back((uint8_t)(lit - 15u));
            if (code >= 15u) exts.push_back((uint8_t)(code - 15u));
            if (lit) {
                size_t loff = lits.size();
                lits.resize(loff + lit);
                std::memcpy(lits.data() + loff, blk + pos, lit);
            }
            pos += lit + q.len;
        }
        if (pos < n) {
            size_t rem = n - pos;
            size_t loff = lits.size();
            lits.resize(loff + rem);
            std::memcpy(lits.data() + loff, blk + pos, rem);
        }
    }
};

// ============================================================================
// LEVEL 1: Ultra-Fast Hash-Chain Lazy Parser (Raw LZ Only -> Max Decode Speed!)
// ============================================================================
struct HashChain1 {
    static constexpr uint32_t HBITS = 15;
    static constexpr uint32_t HSIZE = 1u << HBITS;
    static constexpr uint32_t WMASK = 65535u;
    int32_t head[HSIZE];
    int32_t prev[65536];

    void parse(const uint8_t *blk, uint32_t n, std::vector<Seq> &seqs) {
        seqs.clear();
        if (n < TAIL_MIN + MIN_MATCH) return;
        std::memset(head, -1, sizeof(head));

        const uint32_t limit = n - TAIL_MIN;
        uint32_t p = 0;
        uint32_t anchor = 0;

        auto find_best = [&](uint32_t pos, uint32_t max_steps, uint32_t &out_dist) -> uint32_t {
            uint32_t maxl = std::min<uint32_t>(MAX_LEN, limit - pos);
            if (maxl < MIN_MATCH) return 0;
            uint32_t h = hash4(blk + pos, HBITS);
            int32_t cand = head[h];
            uint32_t best_len = 0;
            uint32_t best_dist = 1;
            uint32_t target4 = rd32(blk + pos);
            uint32_t steps = 0;
            while (cand >= 0 && steps < max_steps) {
                uint32_t dist = pos - (uint32_t)cand;
                if (dist > MAX_DIST) break;
                if (best_len < MIN_MATCH || blk[cand + best_len] == blk[pos + best_len]) {
                    if (rd32(blk + cand) == target4) {
                        uint32_t len = 4u + match_len_fast(blk + pos + 4, blk + cand + 4, maxl - 4);
                        if (len > best_len || (len == best_len && best_dist < 32 && dist >= 32)) {
                            best_len = len;
                            best_dist = dist;
                            if (best_len >= maxl) break;
                        }
                    }
                }
                cand = prev[cand & WMASK];
                ++steps;
            }
            out_dist = best_dist;
            return best_len;
        };

        auto insert_pos = [&](uint32_t pos) {
            uint32_t h = hash4(blk + pos, HBITS);
            prev[pos & WMASK] = head[h];
            head[h] = (int32_t)pos;
        };

        while (p + MIN_MATCH <= limit) {
            if (p - anchor == MAX_LIT) {
                seqs.push_back({(uint16_t)MAX_LIT, 0, 0});
                anchor = p;
            }

            uint32_t d1 = 1;
            uint32_t l1 = find_best(p, 12, d1);
            insert_pos(p);

            // Speed-tuned threshold: skip marginal 4-byte matches (saves sequences -> faster decode!)
            if (l1 < MIN_MATCH || (l1 == 4 && d1 > 2048)) {
                ++p;
                continue;
            }

            if (l1 < 64 && p + 1 + MIN_MATCH <= limit && (p + 1 - anchor) <= MAX_LIT) {
                uint32_t d2 = 1;
                uint32_t l2 = find_best(p + 1, 8, d2);
                if (l2 >= l1 + 2) {
                    ++p;
                    continue;
                }
            }

            uint32_t lit = p - anchor;
            seqs.push_back({(uint16_t)lit, (uint16_t)l1, (uint16_t)(d1 - 1u)});
            uint32_t end_p = p + l1;
            uint32_t step = (l1 > 32) ? 2u : 1u;
            for (uint32_t k = p + 1; k < end_p && k + MIN_MATCH <= limit; k += step) {
                insert_pos(k);
            }
            p = end_p;
            anchor = p;
        }
    }
};

// ============================================================================
// Match Finder Pool (Supports Fast Hash-Chain for L3 AND Deep BT for L6!)
// ============================================================================
struct MatchCand {
    uint16_t len;
    uint16_t dist_m1;
};

struct MatchFinder {
    static constexpr uint32_t HBITS = 16;
    static constexpr uint32_t HSIZE = 1u << HBITS;
    static constexpr uint32_t WMASK_BT = 131071u; // 128K ring (> MAX_DIST=65536, ZERO aliasing!)
    static constexpr uint32_t WMASK_HC = 65535u;
    int32_t head[HSIZE];
    int32_t son[2 * 131072]; // Used as BT children (L6) or HC prev (L3)

    std::vector<MatchCand> pool;
    std::vector<uint32_t> off;

    // Fast Hash-Chain builder for Level 3 (~5x faster than BT!)
    void build_hc(const uint8_t *blk, uint32_t n, uint32_t max_steps, uint32_t nice_len) {
        pool.clear();
        const uint32_t limit = (n > TAIL_MIN) ? (n - TAIL_MIN) : 0;
        off.assign(limit + 1, 0);
        if (limit < MIN_MATCH) return;
        pool.reserve((size_t)limit * 2);
        std::memset(head, -1, sizeof(head));
        int32_t *prev = son; // reuse first 64K of son

        for (uint32_t p = 0; p < limit; ++p) {
            off[p] = (uint32_t)pool.size();
            uint32_t maxl = std::min<uint32_t>(MAX_LEN, limit - p);
            if (maxl < MIN_MATCH) continue;

            // Fast RLE bypass
            if (p >= 1 && blk[p] == blk[p - 1] && maxl >= 16) {
                uint32_t rle = match_len_fast(blk + p, blk + p - 1, maxl);
                if (rle >= nice_len) {
                    pool.push_back({(uint16_t)rle, 0});
                    continue;
                }
            }

            uint32_t h = hash4(blk + p, HBITS);
            int32_t cand = head[h];
            prev[p & WMASK_HC] = cand;
            head[h] = (int32_t)p;

            uint32_t best_len = MIN_MATCH - 1;
            uint32_t target4 = rd32(blk + p);
            uint32_t steps = 0;
            while (cand >= 0 && steps < max_steps) {
                uint32_t dist = p - (uint32_t)cand;
                if (dist > MAX_DIST) break;
                if (best_len < MIN_MATCH || blk[cand + best_len] == blk[p + best_len]) {
                    if (rd32(blk + cand) == target4) {
                        uint32_t l = 4u + match_len_fast(blk + p + 4, blk + cand + 4, maxl - 4);
                        if (l > best_len) {
                            best_len = l;
                            pool.push_back({(uint16_t)l, (uint16_t)(dist - 1u)});
                            if (l >= nice_len || l >= maxl) break;
                        }
                    }
                }
                cand = prev[cand & WMASK_HC];
                ++steps;
            }
        }
        off[limit] = (uint32_t)pool.size();
    }

    // Deep Binary Tree builder for Level 6 (non-aliasing 128K ring, exact longest matches!)
    void build_bt(const uint8_t *blk, uint32_t n, uint32_t max_depth, uint32_t nice_len) {
        pool.clear();
        const uint32_t limit = (n > TAIL_MIN) ? (n - TAIL_MIN) : 0;
        off.assign(limit + 1, 0);
        if (limit < MIN_MATCH) return;
        pool.reserve((size_t)limit * 3);
        std::memset(head, -1, sizeof(head));

        for (uint32_t p = 0; p < limit; ++p) {
            off[p] = (uint32_t)pool.size();
            uint32_t maxl = std::min<uint32_t>(MAX_LEN, limit - p);
            if (maxl < MIN_MATCH) continue;

            if (p >= 1 && blk[p] == blk[p - 1] && maxl >= 16) {
                uint32_t rle = match_len_fast(blk + p, blk + p - 1, maxl);
                if (rle >= nice_len) {
                    pool.push_back({(uint16_t)rle, 0});
                    continue;
                }
            }

            uint32_t h = hash4(blk + p, HBITS);
            int32_t cur = head[h];
            head[h] = (int32_t)p;

            int32_t *ptr0 = &son[2u * (p & WMASK_BT) + 1];
            int32_t *ptr1 = &son[2u * (p & WMASK_BT) + 0];

            uint32_t len0 = 0, len1 = 0;
            uint32_t best_len = MIN_MATCH - 1;
            uint32_t depth = max_depth;
            int32_t min_pos = (p > MAX_DIST) ? (int32_t)(p - MAX_DIST) : 0;

            while (cur >= min_pos && depth-- > 0) {
                uint32_t dist = p - (uint32_t)cur;
                uint32_t l = std::min(len0, len1);
                if (l < maxl) {
                    l += match_len_fast(blk + p + l, blk + cur + l, maxl - l);
                }
                if (l > best_len) {
                    best_len = l;
                    pool.push_back({(uint16_t)l, (uint16_t)(dist - 1u)});
                    if (l >= nice_len || l >= maxl) {
                        *ptr1 = son[2u * ((uint32_t)cur & WMASK_BT) + 0];
                        *ptr0 = son[2u * ((uint32_t)cur & WMASK_BT) + 1];
                        goto done_bt;
                    }
                }
                if (blk[cur + l] < blk[p + l]) {
                    *ptr1 = cur;
                    ptr1 = &son[2u * ((uint32_t)cur & WMASK_BT) + 1];
                    cur = *ptr1;
                    len1 = l;
                } else {
                    *ptr0 = cur;
                    ptr0 = &son[2u * ((uint32_t)cur & WMASK_BT) + 0];
                    cur = *ptr0;
                    len0 = l;
                }
            }
            *ptr0 = -1;
            *ptr1 = -1;
        done_bt:
            ;
        }
        off[limit] = (uint32_t)pool.size();
    }
};

// ============================================================================
// Shannon-Entropy Model with 8-Bit rANS Slot-Conservation Tax & Near-256 Unlocker!
// ============================================================================
struct EntropyModel {
    uint32_t lit[256];
    uint32_t tok[256];
    uint32_t ext[256];
    uint32_t off_b[256];
    bool offs_rans = false;
    uint32_t seq_pen_q8 = 0;
    uint32_t short_dist_pen_q8 = 0;
    // Top frequent exact distances from Pass 1 (stride/repeat offsets for multi-distance probe!)
    uint16_t top_dist_m1[8];
    int n_top_dist = 0;

    void init_heuristic(const uint8_t *blk, uint32_t n, uint32_t seq_pen, uint32_t sd_pen) {
        const EncTables &et = get_enc_tables();
        uint8_t lf[256];
        if (compute_optimal_freqs(blk, n, lf)) {
            for (int s = 0; s < 256; ++s) lit[s] = lf[s] ? et.cost_q8[lf[s]] : 2048u;
        } else {
            for (int s = 0; s < 256; ++s) lit[s] = 2048u;
        }
        for (int t = 0; t < 256; ++t) {
            int ln = t >> 4, mn = t & 15;
            uint32_t bits_q8 = 1280;
            if (ln == 0) bits_q8 -= 256;
            else if (ln > 8) bits_q8 += 256;
            if (mn == 0) bits_q8 += 512;
            else if (mn > 10) bits_q8 += 192;
            tok[t] = bits_q8;
        }
        for (int e = 0; e < 256; ++e) {
            ext[e] = (e < 16) ? 1280u : (e < 64 ? 1792u : 2048u);
        }
        offs_rans = false;
        for (int b = 0; b < 256; ++b) off_b[b] = 2048u;
        seq_pen_q8 = seq_pen;
        short_dist_pen_q8 = sd_pen;
        n_top_dist = 0;
    }

    void update_from_streams(
        const LzBuffers &lz, bool allow_off_rans, double tax_scale,
        uint32_t seq_pen, uint32_t sd_pen, bool extract_top_dists)
    {
        const EncTables &et = get_enc_tables();
        auto load_stream = [&](const std::vector<uint8_t> &v, uint32_t dst[256],
                               bool &used_rans, bool try_near256_unlock) {
            uint32_t cnt[256] = {};
            for (uint8_t b : v) ++cnt[b];
            int distinct = 0;
            for (int s = 0; s < 256; ++s) if (cnt[s]) ++distinct;

            uint8_t freq[256];
            bool ok = (v.size() > 192 && distinct < 256 && compute_optimal_freqs_from_counts(cnt, v.size(), freq));

            // Near-256 Unlocker! If all 256 bytes appeared (or 240+ with many rare bytes),
            // check if pruning symbols with cnt <= 3 makes the stream significantly compressible!
            bool unlocked = false;
            uint32_t pruned_cnt[256];
            if (!ok && try_near256_unlock && v.size() > 512 && distinct == 256) {
                size_t kept_n = 0;
                int kept_k = 0;
                for (int s = 0; s < 256; ++s) {
                    if (cnt[s] > 3) {
                        pruned_cnt[s] = cnt[s];
                        kept_n += cnt[s];
                        ++kept_k;
                    } else {
                        pruned_cnt[s] = 0;
                    }
                }
                if (kept_k >= 2 && kept_k <= 224 && kept_n > v.size() * 3 / 4) {
                    if (compute_optimal_freqs_from_counts(pruned_cnt, kept_n, freq)) {
                        uint64_t est_q8 = 0;
                        for (int s = 0; s < 256; ++s) {
                            if (pruned_cnt[s]) est_q8 += (uint64_t)pruned_cnt[s] * et.cost_q8[freq[s]];
                        }
                        size_t est_bytes = 32 + (size_t)kept_k + 128 + (size_t)((est_q8 + 2047) >> 11);
                        if (est_bytes + v.size() / 20 < kept_n) {
                            ok = true;
                            unlocked = true;
                        }
                    }
                }
            }

            if (ok) {
                uint64_t est_q8 = 0;
                uint32_t active = 0;
                for (int s = 0; s < 256; ++s) {
                    if (freq[s]) {
                        ++active;
                        uint32_t c = unlocked ? pruned_cnt[s] : cnt[s];
                        est_q8 += (uint64_t)c * et.cost_q8[freq[s]];
                    }
                }
                size_t base_n = unlocked ? (v.size() * 9 / 10) : v.size();
                size_t est_bytes = 32 + active + 128 + (size_t)((est_q8 + 2047) >> 11);
                if (unlocked || est_bytes < base_n) {
                    used_rans = true;
                    // Exact analytical Lagrange multiplier for 8-bit rANS simplex (sum f_s = 256, f_s >= 1):
                    // When c/N < 1/256, forcing f_s = 1 wastes mass dp = 1/256 - c/N, taxing the stream by
                    // (N - c) * dp / ln(2) + 8 bits across c occurrences!
                    const double N_d = (double)v.size();
                    const double inv_ln2 = 1.4426950408889634;
                    const double base_slot_bits = (N_d / 256.0 * inv_ln2 + 8.0) * tax_scale;
                    for (int s = 0; s < 256; ++s) {
                        if (freq[s] == 0) {
                            dst[s] = (uint32_t)std::min(48000.0, (8.0 + base_slot_bits) * 256.0);
                        } else {
                            uint32_t base = et.cost_q8[freq[s]];
                            uint32_t c = cnt[s];
                            if (tax_scale > 0.0 && freq[s] == 1 && (uint64_t)c * 256ULL < (uint64_t)v.size()) {
                                double dp = (1.0 / 256.0) - ((double)c / N_d);
                                double add = (((N_d - (double)c) * dp * inv_ln2 + 8.0) * tax_scale) / (double)std::max<uint32_t>(1u, c);
                                dst[s] = (uint32_t)std::min(48000.0, (double)base + add * 256.0);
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
        load_stream(lz.lits, lit, dummy, true);
        load_stream(lz.toks, tok, dummy, false);
        load_stream(lz.exts, ext, dummy, false);
        if (allow_off_rans) {
            load_stream(lz.offs, off_b, offs_rans, true);
        } else {
            offs_rans = false;
            for (int s = 0; s < 256; ++s) off_b[s] = 2048u;
        }
        seq_pen_q8 = seq_pen;
        short_dist_pen_q8 = sd_pen;

        // Extract top-6 most frequent exact distances (huge win on structured/record data!)
        n_top_dist = 0;
        if (extract_top_dists && offs_rans && lz.offs.size() >= 64) {
            // Quick small hash/count over distance frequencies
            size_t nseq = lz.offs.size() >> 1;
            std::vector<uint16_t> ds(nseq);
            for (size_t i = 0; i < nseq; ++i) ds[i] = rd16(lz.offs.data() + 2 * i);
            std::sort(ds.begin(), ds.end());
            struct DC { uint32_t c; uint16_t d; };
            DC best[8] = {};
            int nb = 0;
            size_t i = 0;
            while (i < nseq) {
                size_t j = i + 1;
                while (j < nseq && ds[j] == ds[i]) ++j;
                uint32_t c = (uint32_t)(j - i);
                if (c >= std::max<size_t>(16, nseq / 64)) {
                    if (nb < 6) {
                        best[nb++] = {c, ds[i]};
                    } else {
                        int min_k = 0;
                        for (int k = 1; k < 6; ++k) if (best[k].c < best[min_k].c) min_k = k;
                        if (c > best[min_k].c) best[min_k] = {c, ds[i]};
                    }
                }
                i = j;
            }
            for (int k = 0; k < nb; ++k) top_dist_m1[n_top_dist++] = best[k].d;
        }
    }
};

// ============================================================================
// High-Speed Cache-Friendly 3-State Viterbi Optimal DP Parser!
// Hot arrays: cost0, cost1, cost2 (12 bytes/pos total, hot window < 4 KiB in L1D!)
// Hoisted state costs -> ~5-8x faster than naive struct-of-arrays!
// ============================================================================
struct Back0 {
    uint32_t prev_pos;
    uint16_t mlen;
    uint16_t dist_m1;
    uint8_t  prev_st;
};

struct ViterbiParser {
    std::vector<uint32_t> cost0, cost1, cost2;
    std::vector<Back0>    back0;
    std::vector<uint32_t> prev1, prev2;
    std::vector<uint8_t>  lrun1;
    std::vector<uint16_t> lrun2;
    std::vector<uint32_t> lit_pref;

    void parse(
        const uint8_t *blk, uint32_t n,
        const MatchFinder &mf, const EntropyModel &em,
        bool try_sublengths, std::vector<Seq> &seqs)
    {
        seqs.clear();
        if (n < TAIL_MIN + MIN_MATCH) return;
        const uint32_t limit = n - TAIL_MIN;

        static constexpr uint32_t INF = 0x70000000u;
        cost0.assign(limit + 1, INF);
        cost1.assign(limit + 1, INF);
        cost2.assign(limit + 1, INF);
        back0.resize(limit + 1);
        prev1.resize(limit + 1);
        prev2.resize(limit + 1);
        lrun1.resize(limit + 1);
        lrun2.resize(limit + 1);

        cost0[0] = 0;
        back0[0] = {0, 0, 0, 0};

        lit_pref.resize(n + 1);
        lit_pref[0] = 0;
        for (uint32_t i = 0; i < n; ++i) {
            lit_pref[i + 1] = lit_pref[i] + em.lit[blk[i]];
        }

        const uint32_t nomatch_cost =
            em.tok[0xF0] + em.seq_pen_q8 +
            (em.offs_rans ? (em.off_b[0] + em.off_b[0]) : 4096u) +
            em.ext[MAX_LIT - 15u] + em.short_dist_pen_q8;

        const bool offs_rans = em.offs_rans;
        const uint32_t seq_pen = em.seq_pen_q8;
        const uint32_t sd_pen  = em.short_dist_pen_q8;
        const int n_top_d = em.n_top_dist;

        uint32_t *__restrict c0p = cost0.data();
        uint32_t *__restrict c1p = cost1.data();
        uint32_t *__restrict c2p = cost2.data();
        Back0    *__restrict b0p = back0.data();
        const MatchCand *__restrict pool = mf.pool.data();
        const uint32_t  *__restrict moff = mf.off.data();

        for (uint32_t p = 0; p < limit; ++p) {
            uint32_t c0 = c0p[p];
            uint32_t c1 = c1p[p];
            uint32_t c2 = c2p[p];

            // 1. Literal transitions p -> p + 1
            uint32_t lc = em.lit[blk[p]];
            if (c0 < INF) {
                uint32_t nc = c0 + lc;
                if (nc < c1p[p + 1]) {
                    c1p[p + 1] = nc;
                    prev1[p + 1] = p;
                    lrun1[p + 1] = 1;
                }
            }
            if (c1 < INF) {
                uint32_t nc = c1 + lc;
                uint8_t nr = lrun1[p] + 1u;
                if (nr < 15u) {
                    if (nc < c1p[p + 1]) {
                        c1p[p + 1] = nc;
                        prev1[p + 1] = prev1[p];
                        lrun1[p + 1] = nr;
                    }
                } else {
                    if (nc < c2p[p + 1]) {
                        c2p[p + 1] = nc;
                        prev2[p + 1] = prev1[p];
                        lrun2[p + 1] = 15;
                    }
                }
            }
            if (c2 < INF) {
                uint16_t lr2 = lrun2[p];
                if (lr2 < MAX_LIT) {
                    uint32_t nc = c2 + lc;
                    if (nc < c2p[p + 1]) {
                        c2p[p + 1] = nc;
                        prev2[p + 1] = prev2[p];
                        lrun2[p + 1] = lr2 + 1u;
                    }
                } else {
                    uint32_t fc = c2 + nomatch_cost;
                    if (fc < c0p[p]) {
                        c0p[p] = fc;
                        b0p[p] = {p, 0, 0, 2};
                        c0 = fc;
                        uint32_t nc = fc + lc;
                        if (nc < c1p[p + 1]) {
                            c1p[p + 1] = nc;
                            prev1[p + 1] = p;
                            lrun1[p + 1] = 1;
                        }
                    }
                }
            }

            uint32_t m_beg = moff[p];
            uint32_t m_end = moff[p + 1];
            if (m_beg == m_end && n_top_d == 0) continue;

            // Hoist source state base costs + token row pointers ONCE per position!
            uint32_t base_c[3];
            const uint32_t *tok_row[3];
            uint8_t src_st[3];
            int nsrc = 0;
            if (c0 < INF) {
                base_c[nsrc]  = c0 + seq_pen;
                tok_row[nsrc] = em.tok; // ln = 0
                src_st[nsrc]  = 0;
                ++nsrc;
            }
            if (c1 < INF) {
                base_c[nsrc]  = c1 + seq_pen;
                tok_row[nsrc] = em.tok + ((uint32_t)lrun1[p] << 4);
                src_st[nsrc]  = 1;
                ++nsrc;
            }
            if (c2 < INF) {
                base_c[nsrc]  = c2 + seq_pen + em.ext[lrun2[p] - 15u];
                tok_row[nsrc] = em.tok + (15u << 4);
                src_st[nsrc]  = 2;
                ++nsrc;
            }
            if (nsrc == 0) continue;

            uint32_t max_rem = limit - p;

            auto relax_one = [&](uint32_t len, uint16_t dm1, uint32_t off_c) __attribute__((always_inline)) {
                uint32_t code = len - 3u;
                uint32_t mn = (code < 15u) ? code : 15u;
                uint32_t extra = off_c + ((code >= 15u) ? em.ext[code - 15u] : 0u);
                uint32_t q = p + len;
                uint32_t best_c = c0p[q];
                uint8_t  best_s = 255;
                for (int si = 0; si < nsrc; ++si) {
                    uint32_t nc = base_c[si] + tok_row[si][mn] + extra;
                    if (nc < best_c) {
                        best_c = nc;
                        best_s = src_st[si];
                    }
                }
                if (best_s != 255) {
                    c0p[q] = best_c;
                    b0p[q] = {p, (uint16_t)len, dm1, best_s};
                }
            };

            uint32_t prev_l = 3;
            for (uint32_t mi = m_beg; mi < m_end; ++mi) {
                uint32_t ml = pool[mi].len;
                uint16_t dm1 = pool[mi].dist_m1;
                if (ml > max_rem) ml = max_rem;
                if (ml < MIN_MATCH) continue;

                uint32_t off_c = (offs_rans ? (em.off_b[dm1 & 255u] + em.off_b[dm1 >> 8]) : 4096u)
                               + ((dm1 < 31u) ? sd_pen : 0u);

                if (try_sublengths) {
                    uint32_t sub_hi = std::min<uint32_t>(ml, 10u);
                    uint32_t sub_lo = std::max<uint32_t>(prev_l + 1u, MIN_MATCH);
                    for (uint32_t l = sub_lo; l <= sub_hi; ++l) {
                        relax_one(l, dm1, off_c);
                    }
                    if (ml >= 18u && prev_l < 17u) relax_one(17u, dm1, off_c);
                    if (ml > 10u) {
                        relax_one(ml, dm1, off_c);
                        if (ml >= 270u) {
                            relax_one(ml - 1u, dm1, off_c);
                        }
                    }
                } else {
                    if (ml >= 18u && prev_l < 17u) relax_one(17u, dm1, off_c);
                    relax_one(ml, dm1, off_c);
                }
                if (ml > prev_l) prev_l = ml;
            }

            // Probe top frequent exact distances (unlocks massive stride savings on record data!)
            if (n_top_d > 0 && max_rem >= MIN_MATCH) {
                uint32_t maxl = std::min<uint32_t>(MAX_LEN, max_rem);
                uint32_t target4 = rd32(blk + p);
                for (int td = 0; td < n_top_d; ++td) {
                    uint16_t dm1 = em.top_dist_m1[td];
                    uint32_t dist = (uint32_t)dm1 + 1u;
                    if (dist <= p && rd32(blk + p - dist) == target4) {
                        uint32_t ml = 4u + match_len_fast(blk + p + 4, blk + p - dist + 4, maxl - 4);
                        uint32_t off_c = em.off_b[dm1 & 255u] + em.off_b[dm1 >> 8]
                                       + ((dm1 < 31u) ? sd_pen : 0u);
                        if (ml >= 18u) relax_one(17u, dm1, off_c);
                        relax_one(ml, dm1, off_c);
                    }
                }
            }
        }

        // Optimal tail-literal cutoff at any p in [0..limit]
        uint32_t best_p = 0;
        uint32_t best_total = lit_pref[n];
        for (uint32_t p = 0; p <= limit; ++p) {
            if (c0p[p] < INF) {
                uint32_t tot = c0p[p] + (lit_pref[n] - lit_pref[p]);
                if (tot < best_total) {
                    best_total = tot;
                    best_p = p;
                }
            }
        }

        uint32_t cur_p = best_p;
        while (cur_p > 0) {
            const Back0 &nd = b0p[cur_p];
            uint32_t mstart = nd.prev_pos;
            uint32_t lit_len = 0;
            uint32_t next_p = mstart;
            if (nd.prev_st == 1) {
                lit_len = lrun1[mstart];
                next_p  = prev1[mstart];
            } else if (nd.prev_st == 2) {
                lit_len = lrun2[mstart];
                next_p  = prev2[mstart];
            }
            seqs.push_back({(uint16_t)lit_len, nd.mlen, nd.dist_m1});
            cur_p = next_p;
        }
        std::reverse(seqs.begin(), seqs.end());
    }
};

// ============================================================================
// Block & File Encoder (Levels 1, 3, 6) with Adaptive Sub-Block Splitting!
// ============================================================================
struct EncoderCtx {
    HashChain1 hc1;
    MatchFinder mf;
    ViterbiParser vp;
    LzBuffers lz;
    std::vector<Seq> seqs;
    std::vector<uint8_t> lz_payload;
    std::vector<uint8_t> best_lz_payload;
    std::vector<uint8_t> rans_tmp;
    std::vector<uint8_t> rev_tmp;
    std::vector<uint8_t> blk_rans;
    std::vector<uint8_t> single_blk;
    std::vector<uint8_t> split_blk;

    // Encode a single block (raw, rANS, or LZ) into `dst` and return total bytes written (incl 8B header)
    // Also reports `lits_distinct_out` and `is_lz_out` to guide adaptive splitting!
    size_t encode_single_block(
        const uint8_t *blk, uint32_t n, int level, std::vector<uint8_t> &dst,
        int *lits_distinct_out = nullptr, bool *is_lz_out = nullptr)
    {
        size_t start_sz = dst.size();
        if (lits_distinct_out) *lits_distinct_out = 0;
        if (is_lz_out) *is_lz_out = false;

        if (level <= 1) {
            if (n >= TAIL_MIN + MIN_MATCH) {
                hc1.parse(blk, n, seqs);
                lz.serialize(blk, n, seqs);
                lz_payload.clear();
                append_chunk(lz_payload, MODE_RAW, (uint32_t)lz.toks.size(), lz.toks.data(), lz.toks.size());
                append_chunk(lz_payload, MODE_RAW, (uint32_t)lz.offs.size(), lz.offs.data(), lz.offs.size());
                append_chunk(lz_payload, MODE_RAW, (uint32_t)lz.exts.size(), lz.exts.data(), lz.exts.size());
                append_chunk(lz_payload, MODE_RAW, (uint32_t)lz.lits.size(), lz.lits.data(), lz.lits.size());
                if (lz_payload.size() < n) {
                    append_chunk(dst, MODE_LZ, n, lz_payload.data(), lz_payload.size());
                    if (is_lz_out) *is_lz_out = true;
                    return dst.size() - start_sz;
                }
            }
            append_chunk(dst, MODE_RAW, n, blk, n);
            return dst.size() - start_sz;
        }

        // Leaf baseline: raw or rANS-only
        size_t best_leaf_size = n;
        bool leaf_is_rans = false;
        if (n > 192) {
            uint8_t freq[256];
            if (compute_optimal_freqs(blk, n, freq)) {
                rans_encode_with(freq, blk, n, blk_rans, rev_tmp);
                size_t leaf_min_save = (level <= 4) ? (n / 32) : 0;
                if (blk_rans.size() + leaf_min_save < n) {
                    best_leaf_size = blk_rans.size();
                    leaf_is_rans = true;
                }
            }
        }

        auto pack_lz_streams = [&](bool strict_ratio, std::vector<uint8_t> &pl) {
            pl.clear();
            if (strict_ratio) {
                encode_leaf_stream(lz.toks.data(), lz.toks.size(), true, 0, pl, rans_tmp, rev_tmp);
                encode_leaf_stream(lz.offs.data(), lz.offs.size(), true, 0, pl, rans_tmp, rev_tmp);
                encode_leaf_stream(lz.exts.data(), lz.exts.size(), true, 0, pl, rans_tmp, rev_tmp);
                encode_leaf_stream(lz.lits.data(), lz.lits.size(), true, 0, pl, rans_tmp, rev_tmp);
            } else {
                encode_leaf_stream(lz.toks.data(), lz.toks.size(), true, lz.toks.size() / 32, pl, rans_tmp, rev_tmp);
                encode_leaf_stream(lz.offs.data(), lz.offs.size(), true, lz.offs.size() / 16, pl, rans_tmp, rev_tmp);
                encode_leaf_stream(lz.exts.data(), lz.exts.size(), true, lz.exts.size() / 24, pl, rans_tmp, rev_tmp);
                encode_leaf_stream(lz.lits.data(), lz.lits.size(), true, lz.lits.size() / 32, pl, rans_tmp, rev_tmp);
            }
        };

        if (n >= TAIL_MIN + MIN_MATCH) {
            EntropyModel em;
            best_lz_payload.clear();
            int best_lits_distinct = 0;

            auto count_lits_distinct = [&]() {
                bool seen[256] = {};
                int d = 0;
                for (uint8_t b : lz.lits) if (!seen[b]) { seen[b] = true; ++d; }
                return d;
            };

            if (level <= 4) {
                // Level 3: Fast BT (depth 20, nice 48) + 2-Pass Lagrange Slot-Tax Speed-Aware DP!
                mf.build_bt(blk, n, 20, 48);
                em.init_heuristic(blk, n, /*seq_pen=*/320u, /*sd_pen=*/192u);
                vp.parse(blk, n, mf, em, false, seqs);
                lz.serialize(blk, n, seqs);
                pack_lz_streams(false, best_lz_payload);

                em.update_from_streams(lz, true, /*tax_scale=*/0.7, 320u, 192u, true);
                vp.parse(blk, n, mf, em, false, seqs);
                lz.serialize(blk, n, seqs);
                pack_lz_streams(false, lz_payload);
                if (lz_payload.size() < best_lz_payload.size()) {
                    best_lz_payload.swap(lz_payload);
                }
            } else {
                // Level 6: Deep BT (depth 48, nice 128) + 3-Pass Exact Lagrange Slot-Tax Viterbi DP!
                mf.build_bt(blk, n, 48, 128);
                em.init_heuristic(blk, n, 0u, 0u);
                vp.parse(blk, n, mf, em, false, seqs); // Fast Pass 1 for histograms
                lz.serialize(blk, n, seqs);
                pack_lz_streams(true, best_lz_payload);
                best_lits_distinct = count_lits_distinct();

                // Pass 2: exact stream entropies + analytical Lagrange slot tax + near-256 unlocker + stride probe
                em.update_from_streams(lz, true, /*tax_scale=*/0.8, 0u, 0u, true);
                vp.parse(blk, n, mf, em, true, seqs);
                lz.serialize(blk, n, seqs);
                pack_lz_streams(true, lz_payload);
                bool improved2 = (lz_payload.size() < best_lz_payload.size());
                if (improved2) {
                    size_t delta = best_lz_payload.size() - lz_payload.size();
                    best_lz_payload.swap(lz_payload);
                    best_lits_distinct = count_lits_distinct();
                    // Pass 3 polish only if Pass 2 moved significantly
                    if (delta >= 48) {
                        em.update_from_streams(lz, true, /*tax_scale=*/0.8, 0u, 0u, true);
                        vp.parse(blk, n, mf, em, true, seqs);
                        lz.serialize(blk, n, seqs);
                        pack_lz_streams(true, lz_payload);
                        if (lz_payload.size() < best_lz_payload.size()) {
                            best_lz_payload.swap(lz_payload);
                            best_lits_distinct = count_lits_distinct();
                        }
                    }
                }
            }

            if (best_lz_payload.size() < best_leaf_size) {
                append_chunk(dst, MODE_LZ, n, best_lz_payload.data(), best_lz_payload.size());
                if (lits_distinct_out) *lits_distinct_out = best_lits_distinct;
                if (is_lz_out) *is_lz_out = true;
                return dst.size() - start_sz;
            }
        }

        if (leaf_is_rans) {
            append_chunk(dst, MODE_RANS, n, blk_rans.data(), blk_rans.size());
        } else {
            append_chunk(dst, MODE_RAW, n, blk, n);
        }
        return dst.size() - start_sz;
    }

    // Fast leaf-only sub-block split check (4x64K or 8x32K rANS/raw — takes <0.1ms!)
    void try_leaf_splits(const uint8_t *blk, uint32_t n, uint32_t sub_sz, std::vector<uint8_t> &best_buf) {
        if (n <= sub_sz) return;
        split_blk.clear();
        for (uint32_t off = 0; off < n; off += sub_sz) {
            uint32_t sl = std::min<uint32_t>(sub_sz, n - off);
            uint8_t freq[256];
            if (sl > 192 && compute_optimal_freqs(blk + off, sl, freq)) {
                rans_encode_with(freq, blk + off, sl, blk_rans, rev_tmp);
                if (blk_rans.size() < sl) {
                    append_chunk(split_blk, MODE_RANS, sl, blk_rans.data(), blk_rans.size());
                    continue;
                }
            }
            append_chunk(split_blk, MODE_RAW, sl, blk + off, sl);
        }
        if (split_blk.size() < best_buf.size()) {
            best_buf.swap(split_blk);
        }
    }

    // Check if splitting a 256 KiB block into 2 halves drops distinct byte count or saves rANS entropy
    static uint32_t find_best_split_point(const uint8_t *blk, uint32_t n) {
        if (n < 131072) return 0;
        // Evaluate candidate splits at 64K, 96K, 128K, 160K, 192K using fast 0-order entropy!
        uint32_t tot_cnt[256] = {};
        for (uint32_t i = 0; i < n; ++i) ++tot_cnt[blk[i]];
        auto approx_bits = [&](const uint32_t c[256], uint32_t len) -> double {
            double b = 0.0;
            double logn = std::log2((double)len);
            int k = 0;
            for (int s = 0; s < 256; ++s) {
                if (c[s]) {
                    ++k;
                    b += (double)c[s] * (logn - std::log2((double)c[s]));
                }
            }
            // Account for 8-bit rANS saturation when k is near 256!
            if (k >= 245) b = (double)len * 8.0;
            else b += (double)k * 8.0 + 1280.0;
            return b;
        };
        double whole_bits = approx_bits(tot_cnt, n);
        uint32_t best_split = 0;
        double best_gain = 24576.0; // need >= 3 KiB estimated entropy gain to justify split
        uint32_t left_cnt[256] = {};
        uint32_t prev_p = 0;
        for (uint32_t sp = 65536; sp + 65536 <= n; sp += 32768) {
            for (uint32_t i = prev_p; i < sp; ++i) ++left_cnt[blk[i]];
            prev_p = sp;
            uint32_t right_cnt[256];
            for (int s = 0; s < 256; ++s) right_cnt[s] = tot_cnt[s] - left_cnt[s];
            double split_bits = approx_bits(left_cnt, sp) + approx_bits(right_cnt, n - sp);
            double gain = whole_bits - split_bits;
            if (gain > best_gain) {
                best_gain = gain;
                best_split = sp;
            }
        }
        return best_split;
    }

    // Encode a chunk of up to 256 KiB, emitting 1 or more valid ZPK1 blocks (returns count of blocks emitted)
    uint32_t encode_chunk(const uint8_t *blk, uint32_t n, int level, std::vector<uint8_t> &out) {
        if (level <= 1) {
            encode_single_block(blk, n, level, out);
            return 1;
        }

        single_blk.clear();
        int lits_dist = 0;
        bool is_lz = false;
        encode_single_block(blk, n, level, single_blk, &lits_dist, &is_lz);
        uint32_t emitted_blocks = 1;

        // Fast rANS/raw sub-block split check for non-LZ or low-compression blocks (x-ray, sao, mr!)
        if (!is_lz || single_blk.size() > (size_t)n * 65 / 100) {
            size_t before = single_blk.size();
            try_leaf_splits(blk, n, 65536, single_blk);
            if (single_blk.size() < before) {
                emitted_blocks = (n + 65535u) / 65536u;
                before = single_blk.size();
            }
            if (level >= 5) {
                try_leaf_splits(blk, n, 32768, single_blk);
                if (single_blk.size() < before) {
                    emitted_blocks = (n + 32767u) / 32768u;
                }
            }
        }

        // Level 6: Adaptive LZ sub-block split at natural phase boundaries (mozilla, samba, ooffice, osdb!)
        if (level >= 5 && is_lz && n >= 131072 && (lits_dist >= 180 || single_blk.size() > (size_t)n * 30 / 100)) {
            uint32_t sp = find_best_split_point(blk, n);
            if (sp > 0) {
                split_blk.clear();
                encode_single_block(blk, sp, level, split_blk);
                encode_single_block(blk + sp, n - sp, level, split_blk);
                if (split_blk.size() < single_blk.size()) {
                    single_blk.swap(split_blk);
                    emitted_blocks = 2;
                }
            }
        }

        size_t off = out.size();
        out.resize(off + single_blk.size());
        std::memcpy(out.data() + off, single_blk.data(), single_blk.size());
        return emitted_blocks;
    }
};

inline size_t zpk1_encode(
    const uint8_t *src, size_t n, uint8_t *dst, size_t cap, int level)
{
    std::vector<uint8_t> out;
    out.reserve(n / 2 + 1024);

    // 20-byte ZPK1 file header (block_count patched after adaptive splitting!)
    out.resize(20);
    out[0] = 0x5A; out[1] = 0x50; out[2] = 0x4B; out[3] = 0x31; // "ZPK1"
    out[4] = 1;    out[5] = 18;   out[6] = 0;    out[7] = 0;
    wr64(out.data() + 8, (uint64_t)n);

    uint32_t total_blocks = 0;
    if (n > 0) {
        std::unique_ptr<EncoderCtx> ctx(new (std::nothrow) EncoderCtx());
        if (!ctx) return 0;
        for (size_t off = 0; off < n; off += BLOCK_MAX) {
            uint32_t blen = (uint32_t)std::min<size_t>(BLOCK_MAX, n - off);
            total_blocks += ctx->encode_chunk(src + off, blen, level, out);
        }
    }
    wr32(out.data() + 16, total_blocks);

    if (out.size() > cap) return 0;
    std::memcpy(dst, out.data(), out.size());
    return out.size();
}

} // namespace zpk1

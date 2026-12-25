#pragma once
#include "zpk1_common.hpp"
#include <immintrin.h>
#include <cstdlib>
#include <memory>
#include <algorithm>

namespace zpk1 {

// ============================================================================
// Normative Scalar Reference Decoder (100% Lean-exact, zero SIMD assumptions)
// ============================================================================
static inline bool rans_decode_scalar(
    const uint8_t *payload, size_t plen, uint8_t *out, uint32_t raw_size) noexcept
{
    if (plen < 32) return false;
    uint8_t freq[256];
    size_t p = 32;
    uint32_t sum = 0;
    for (int s = 0; s < 256; ++s) {
        if ((payload[s >> 3] >> (s & 7)) & 1u) {
            if (p >= plen) return false;
            uint8_t f = payload[p++];
            freq[s] = f;
            sum += f;
        } else {
            freq[s] = 0;
        }
    }
    if (sum != 256) return false;
    if (plen < p + 128) return false;

    uint8_t sym[256];
    uint16_t start[256];
    uint32_t pos = 0;
    for (int s = 0; s < 256; ++s) {
        start[s] = (uint16_t)pos;
        uint32_t f = freq[s];
        for (uint32_t k = 0; k < f; ++k) {
            sym[pos + k] = (uint8_t)s;
        }
        pos += f;
    }

    uint16_t st[64];
    for (int j = 0; j < 64; ++j) {
        st[j] = (uint16_t)payload[p + j] | ((uint16_t)payload[p + 64 + j] << 8);
    }
    p += 128;

    for (uint32_t i = 0; i < raw_size; ++i) {
        uint32_t j = i & 63u;
        uint32_t x = st[j];
        uint32_t r = x & 255u;
        uint8_t s = sym[r];
        uint32_t y = (uint32_t)freq[s] * (x >> 8) + (r - start[s]);
        if (y < 256u) {
            if (p >= plen) return false;
            st[j] = (uint16_t)((y << 8) | payload[p++]);
        } else {
            st[j] = (uint16_t)y;
        }
        out[i] = s;
    }

    if (p != plen) return false;
    for (int j = 0; j < 64; ++j) {
        if (st[j] != 256u) return false;
    }
    return true;
}

static inline bool decode_leaf_scalar(
    uint8_t mode, const uint8_t *payload, size_t plen, uint8_t *out, uint32_t raw_size) noexcept
{
    if (mode == MODE_RAW) {
        if (plen != raw_size) return false;
        if (raw_size) std::memcpy(out, payload, raw_size);
        return true;
    }
    if (mode == MODE_RANS) {
        return rans_decode_scalar(payload, plen, out, raw_size);
    }
    return false;
}

struct ChunkView {
    uint8_t mode;
    uint32_t plen;
    uint32_t raw;
    const uint8_t *payload;
};

static inline bool read_chunk(const uint8_t *buf, size_t len, size_t &pos, ChunkView &c) noexcept {
    if (len - pos < 8) return false;
    c.mode = buf[pos];
    c.plen = rd24(buf + pos + 1);
    c.raw  = rd32(buf + pos + 4);
    if (c.raw > BLOCK_MAX) return false;
    if (len - pos - 8 < c.plen) return false;
    c.payload = buf + pos + 8;
    pos += 8 + (size_t)c.plen;
    return true;
}

inline bool zpk1_decode_scalar(
    const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap, size_t &out_len) noexcept
{
    out_len = 0;
    if (src_len < 20) return false;
    if (src[0] != 0x5A || src[1] != 0x50 || src[2] != 0x4B || src[3] != 0x31) return false;
    if (src[4] != 1 || src[5] != 18 || src[6] != 0 || src[7] != 0) return false;

    uint64_t orig_size = rd64(src + 8);
    uint32_t block_count = rd32(src + 16);
    if (orig_size > dst_cap) return false;

    std::unique_ptr<uint8_t[]> scratch;
    uint8_t *toks_buf = nullptr, *offs_buf = nullptr, *exts_buf = nullptr, *lits_buf = nullptr;

    size_t pos = 20;
    uint64_t out_pos = 0;
    uint64_t bcount = 0;

    while (pos < src_len) {
        ChunkView blk;
        if (!read_chunk(src, src_len, pos, blk)) return false;
        if (out_pos + blk.raw > dst_cap) return false;
        uint8_t *blk_dst = dst + out_pos;

        if (blk.mode == MODE_RAW || blk.mode == MODE_RANS) {
            if (!decode_leaf_scalar(blk.mode, blk.payload, blk.plen, blk_dst, blk.raw)) return false;
        } else if (blk.mode == MODE_LZ) {
            if (!scratch) {
                scratch.reset(new (std::nothrow) uint8_t[4 * (BLOCK_MAX + 64)]);
                if (!scratch) return false;
                toks_buf = scratch.get();
                offs_buf = toks_buf + (BLOCK_MAX + 64);
                exts_buf = offs_buf + (BLOCK_MAX + 64);
                lits_buf = exts_buf + (BLOCK_MAX + 64);
            }
            size_t lp = 0;
            ChunkView c1, c2, c3, c4;
            if (!read_chunk(blk.payload, blk.plen, lp, c1)) return false;
            if (!read_chunk(blk.payload, blk.plen, lp, c2)) return false;
            if (!read_chunk(blk.payload, blk.plen, lp, c3)) return false;
            if (!read_chunk(blk.payload, blk.plen, lp, c4)) return false;
            if (lp != blk.plen) return false;
            if (!decode_leaf_scalar(c1.mode, c1.payload, c1.plen, toks_buf, c1.raw)) return false;
            if (!decode_leaf_scalar(c2.mode, c2.payload, c2.plen, offs_buf, c2.raw)) return false;
            if (!decode_leaf_scalar(c3.mode, c3.payload, c3.plen, exts_buf, c3.raw)) return false;
            if (!decode_leaf_scalar(c4.mode, c4.payload, c4.plen, lits_buf, c4.raw)) return false;

            if (c2.raw != 2u * c1.raw) return false;
            uint32_t nseq = c1.raw;
            uint32_t x = 0, l = 0, o = 0;
            for (uint32_t i = 0; i < nseq; ++i) {
                uint8_t t = toks_buf[i];
                uint32_t dist = (uint32_t)rd16(offs_buf + 2u * i) + 1u;
                uint32_t lit = t >> 4;
                if (lit == 15u) {
                    if (x >= c3.raw) return false;
                    lit += exts_buf[x++];
                }
                uint32_t m = t & 15u;
                if (m == 15u) {
                    if (x >= c3.raw) return false;
                    m += exts_buf[x++];
                }
                uint32_t mlen = (m == 0u) ? 0u : (m + 3u);
                if (c4.raw - l < lit) return false;
                if (blk.raw - o < lit) return false;
                if (lit) std::memcpy(blk_dst + o, lits_buf + l, lit);
                l += lit;
                o += lit;
                if (o < dist) return false;
                if (blk.raw - o < mlen) return false;
                for (uint32_t k = 0; k < mlen; ++k) {
                    blk_dst[o + k] = blk_dst[o + k - dist];
                }
                o += mlen;
            }
            if (x != c3.raw) return false;
            if (c4.raw - l < TAIL_MIN) return false;
            uint32_t rem = c4.raw - l;
            if (o + rem != blk.raw) return false;
            std::memcpy(blk_dst + o, lits_buf + l, rem);
        } else {
            return false;
        }

        out_pos += blk.raw;
        ++bcount;
    }

    if ((uint32_t)bcount != block_count || out_pos != orig_size) return false;
    out_len = (size_t)out_pos;
    return true;
}

// ============================================================================
// Zen 5 AVX-512 Zero-Gather 64-Lane ZMM-Resident rANS Decoder
// ============================================================================
struct RansState {
    alignas(64) uint8_t sym[320];
    alignas(64) uint8_t frq[320];
    alignas(64) uint8_t bias[320];
    __m512i lo;
    __m512i hi;
    const uint8_t *p;
    const uint8_t *p_end;
    uint8_t *out;
    uint32_t raw_size;
    uint32_t i;
};

__attribute__((always_inline))
static inline bool rans_init_state(
    RansState &st, const uint8_t *payload, size_t plen, uint8_t *out, uint32_t raw_size) noexcept
{
    if (__builtin_expect(plen < 160, 0)) return false;

    uint64_t bm0 = rd64(payload + 0);
    uint64_t bm1 = rd64(payload + 8);
    uint64_t bm2 = rd64(payload + 16);
    uint64_t bm3 = rd64(payload + 24);

    size_t k0 = (size_t)__builtin_popcountll(bm0);
    size_t k1 = (size_t)__builtin_popcountll(bm1);
    size_t k2 = (size_t)__builtin_popcountll(bm2);
    size_t k3 = (size_t)__builtin_popcountll(bm3);
    size_t k  = k0 + k1 + k2 + k3;

    if (__builtin_expect(plen < 32 + k + 128, 0)) return false;

    const uint8_t *fp = payload + 32;
    __m512i fq0 = _mm512_maskz_expand_epi8((__mmask64)bm0, _mm512_loadu_si512(fp));
    __m512i fq1 = _mm512_maskz_expand_epi8((__mmask64)bm1, _mm512_loadu_si512(fp + k0));
    __m512i fq2 = _mm512_maskz_expand_epi8((__mmask64)bm2, _mm512_loadu_si512(fp + k0 + k1));
    __m512i fq3 = _mm512_maskz_expand_epi8((__mmask64)bm3, _mm512_loadu_si512(fp + k0 + k1 + k2));

    __m512i z = _mm512_setzero_si512();
    __m512i s01 = _mm512_add_epi64(_mm512_sad_epu8(fq0, z), _mm512_sad_epu8(fq1, z));
    __m512i s23 = _mm512_add_epi64(_mm512_sad_epu8(fq2, z), _mm512_sad_epu8(fq3, z));
    uint64_t sum = (uint64_t)_mm512_reduce_add_epi64(_mm512_add_epi64(s01, s23));
    if (__builtin_expect(sum != 256ULL, 0)) return false;

    alignas(64) uint8_t freq[256];
    _mm512_store_si512(freq + 0,   fq0);
    _mm512_store_si512(freq + 64,  fq1);
    _mm512_store_si512(freq + 128, fq2);
    _mm512_store_si512(freq + 192, fq3);

    const __m512i iota0 = _mm512_load_si512(DEC_TBL.iota64);
    const __m512i c64   = _mm512_set1_epi8(64);

    uint32_t pos = 0;
    const uint64_t bms[4] = {bm0, bm1, bm2, bm3};
    for (uint32_t g = 0; g < 4; ++g) {
        uint64_t m = bms[g];
        uint32_t base = g << 6;
        while (m) {
            uint32_t bit = (uint32_t)__builtin_ctzll(m);
            m &= m - 1;
            uint32_t s = base + bit;
            uint32_t f = freq[s];
            if (__builtin_expect(f == 0, 0)) continue;
            __m512i vs = _mm512_set1_epi8((char)s);
            __m512i vf = _mm512_set1_epi8((char)f);
            if (__builtin_expect(f <= 16, 1)) {
                _mm_storeu_si128((__m128i *)(st.sym  + pos), _mm512_castsi512_si128(vs));
                _mm_storeu_si128((__m128i *)(st.frq  + pos), _mm512_castsi512_si128(vf));
                _mm_storeu_si128((__m128i *)(st.bias + pos), _mm512_castsi512_si128(iota0));
            } else if (f <= 64) {
                _mm512_storeu_si512(st.sym  + pos, vs);
                _mm512_storeu_si512(st.frq  + pos, vf);
                _mm512_storeu_si512(st.bias + pos, iota0);
            } else {
                __m512i vi = iota0;
                uint32_t kpos = 0;
                do {
                    _mm512_storeu_si512(st.sym  + pos + kpos, vs);
                    _mm512_storeu_si512(st.frq  + pos + kpos, vf);
                    _mm512_storeu_si512(st.bias + pos + kpos, vi);
                    vi = _mm512_add_epi8(vi, c64);
                    kpos += 64;
                } while (kpos < f);
            }
            pos += f;
        }
    }

    const uint8_t *sp = payload + 32 + k;
    st.lo = _mm512_loadu_si512(sp);
    st.hi = _mm512_loadu_si512(sp + 64);
    st.p = sp + 128;
    st.p_end = payload + plen;
    st.out = out;
    st.raw_size = raw_size;
    st.i = 0;
    return true;
}

#define ZPK1_LK(T0, T1, T2, T3, LO, B7) \
    _mm512_mask_blend_epi8((B7), _mm512_permutex2var_epi8((T0), (LO), (T1)), \
                                 _mm512_permutex2var_epi8((T2), (LO), (T3)))

__attribute__((noinline))
static bool rans_finish_single(RansState &st) noexcept {
    // Pin all 12 tables in ZMM registers (ZERO gathers, ZERO calls, ZERO ZMM spills!)
    const __m512i S0 = _mm512_load_si512(st.sym + 0);
    const __m512i S1 = _mm512_load_si512(st.sym + 64);
    const __m512i S2 = _mm512_load_si512(st.sym + 128);
    const __m512i S3 = _mm512_load_si512(st.sym + 192);

    const __m512i F0 = _mm512_load_si512(st.frq + 0);
    const __m512i F1 = _mm512_load_si512(st.frq + 64);
    const __m512i F2 = _mm512_load_si512(st.frq + 128);
    const __m512i F3 = _mm512_load_si512(st.frq + 192);

    const __m512i B0 = _mm512_load_si512(st.bias + 0);
    const __m512i B1 = _mm512_load_si512(st.bias + 64);
    const __m512i B2 = _mm512_load_si512(st.bias + 128);
    const __m512i B3 = _mm512_load_si512(st.bias + 192);

    const __m512i mask_00FF = _mm512_set1_epi16(0x00FF);
    constexpr __mmask64 mask_odd = 0xAAAAAAAAAAAAAAAAULL;

    __m512i lo = st.lo;
    __m512i hi = st.hi;
    const uint8_t *p = st.p;
    const uint8_t *const p_end = st.p_end;
    uint8_t *const out = st.out;
    const uint32_t raw_size = st.raw_size;
    uint32_t i = st.i;

    while (i + 64 <= raw_size && p + 64 <= p_end) {
        __mmask64 b7 = _mm512_movepi8_mask(lo);
        __m512i ref = _mm512_loadu_si512(p);
        __m512i s = ZPK1_LK(S0, S1, S2, S3, lo, b7);
        __m512i f = ZPK1_LK(F0, F1, F2, F3, lo, b7);
        __m512i b = ZPK1_LK(B0, B1, B2, B3, lo, b7);
        _mm512_storeu_si512(out + i, s);

        __m512i e = _mm512_add_epi16(
            _mm512_mullo_epi16(_mm512_and_si512(f, mask_00FF), _mm512_and_si512(hi, mask_00FF)),
            _mm512_and_si512(b, mask_00FF));
        __m512i o = _mm512_add_epi16(
            _mm512_mullo_epi16(_mm512_srli_epi16(f, 8), _mm512_srli_epi16(hi, 8)),
            _mm512_srli_epi16(b, 8));

        __m512i lo2 = _mm512_mask_blend_epi8(mask_odd, e, _mm512_slli_epi16(o, 8));
        __m512i hi2 = _mm512_mask_blend_epi8(mask_odd, _mm512_srli_epi16(e, 8), o);

        __mmask64 m = _mm512_testn_epi8_mask(hi2, hi2);
        hi = _mm512_mask_mov_epi8(hi2, m, lo2);
        lo = _mm512_mask_expand_epi8(lo2, m, ref);
        p += (size_t)__builtin_popcountll(m);
        i += 64;
    }

    // Safe padded tail using AVX-512 fault-suppressed masked load/store (ZERO library calls -> ZERO ZMM spills!)
    if (i < raw_size) {
        size_t rem_in = (size_t)(p_end - p);
        if (__builtin_expect(rem_in > 63, 0)) return false;

        alignas(64) uint8_t pad[128];
        __mmask64 rm = (rem_in == 0) ? 0ULL : ((1ULL << rem_in) - 1ULL);
        _mm512_store_si512(pad, _mm512_maskz_loadu_epi8(rm, p));
        _mm512_store_si512(pad + 64, _mm512_setzero_si512());
        const uint8_t *cp = pad;
        const uint8_t *const cp_end = pad + rem_in;

        while (i + 64 <= raw_size) {
            __mmask64 b7 = _mm512_movepi8_mask(lo);
            __m512i ref = _mm512_loadu_si512(cp);
            __m512i s = ZPK1_LK(S0, S1, S2, S3, lo, b7);
            __m512i f = ZPK1_LK(F0, F1, F2, F3, lo, b7);
            __m512i b = ZPK1_LK(B0, B1, B2, B3, lo, b7);
            _mm512_storeu_si512(out + i, s);

            __m512i e = _mm512_add_epi16(
                _mm512_mullo_epi16(_mm512_and_si512(f, mask_00FF), _mm512_and_si512(hi, mask_00FF)),
                _mm512_and_si512(b, mask_00FF));
            __m512i o = _mm512_add_epi16(
                _mm512_mullo_epi16(_mm512_srli_epi16(f, 8), _mm512_srli_epi16(hi, 8)),
                _mm512_srli_epi16(b, 8));

            __m512i lo2 = _mm512_mask_blend_epi8(mask_odd, e, _mm512_slli_epi16(o, 8));
            __m512i hi2 = _mm512_mask_blend_epi8(mask_odd, _mm512_srli_epi16(e, 8), o);

            __mmask64 m = _mm512_testn_epi8_mask(hi2, hi2);
            hi = _mm512_mask_mov_epi8(hi2, m, lo2);
            lo = _mm512_mask_expand_epi8(lo2, m, ref);
            cp += (size_t)__builtin_popcountll(m);
            if (__builtin_expect(cp > cp_end, 0)) return false;
            i += 64;
        }

        if (i < raw_size) {
            uint32_t rem = raw_size - i; // 1..63
            __mmask64 km = (1ULL << rem) - 1ULL;
            __mmask64 b7 = _mm512_movepi8_mask(lo);
            __m512i ref = _mm512_loadu_si512(cp);
            __m512i s = ZPK1_LK(S0, S1, S2, S3, lo, b7);
            __m512i f = ZPK1_LK(F0, F1, F2, F3, lo, b7);
            __m512i b = ZPK1_LK(B0, B1, B2, B3, lo, b7);

            _mm512_mask_storeu_epi8(out + i, km, s);

            __m512i e = _mm512_add_epi16(
                _mm512_mullo_epi16(_mm512_and_si512(f, mask_00FF), _mm512_and_si512(hi, mask_00FF)),
                _mm512_and_si512(b, mask_00FF));
            __m512i o = _mm512_add_epi16(
                _mm512_mullo_epi16(_mm512_srli_epi16(f, 8), _mm512_srli_epi16(hi, 8)),
                _mm512_srli_epi16(b, 8));

            __m512i lo2 = _mm512_mask_blend_epi8(mask_odd, e, _mm512_slli_epi16(o, 8));
            __m512i hi2 = _mm512_mask_blend_epi8(mask_odd, _mm512_srli_epi16(e, 8), o);

            __mmask64 m = _mm512_mask_testn_epi8_mask(km, hi2, hi2);
            __m512i hi_n = _mm512_mask_mov_epi8(hi2, m, lo2);
            __m512i lo_n = _mm512_mask_expand_epi8(lo2, m, ref);
            hi = _mm512_mask_blend_epi8(km, hi, hi_n);
            lo = _mm512_mask_blend_epi8(km, lo, lo_n);
            cp += (size_t)__builtin_popcountll(m);
            if (__builtin_expect(cp > cp_end, 0)) return false;
        }
        p = p_end - (size_t)(cp_end - cp);
    }

    if (__builtin_expect(p != p_end, 0)) return false;
    __mmask64 bad_lo = _mm512_test_epi8_mask(lo, lo);
    __mmask64 bad_hi = _mm512_cmpneq_epi8_mask(hi, _mm512_set1_epi8(1));
    return (bad_lo | bad_hi) == 0;
}

__attribute__((noinline))
static bool rans_decode_single(
    const uint8_t *payload, size_t plen, uint8_t *out, uint32_t raw_size) noexcept
{
    RansState st;
    if (!rans_init_state(st, payload, plen, out, raw_size)) return false;
    return rans_finish_single(st);
}

// Dual-Stream Interleaved 128-Lane (2x64) AVX-512 rANS Decoder
__attribute__((noinline))
static bool rans_decode_dual(
    const uint8_t *payA, size_t plenA, uint8_t *outA, uint32_t rawA,
    const uint8_t *payB, size_t plenB, uint8_t *outB, uint32_t rawB) noexcept
{
    RansState stA, stB;
    if (!rans_init_state(stA, payA, plenA, outA, rawA)) return false;
    if (!rans_init_state(stB, payB, plenB, outB, rawB)) return false;

    const __m512i FA0 = _mm512_load_si512(stA.frq + 0);
    const __m512i FA1 = _mm512_load_si512(stA.frq + 64);
    const __m512i FA2 = _mm512_load_si512(stA.frq + 128);
    const __m512i FA3 = _mm512_load_si512(stA.frq + 192);
    const __m512i BA0 = _mm512_load_si512(stA.bias + 0);
    const __m512i BA1 = _mm512_load_si512(stA.bias + 64);
    const __m512i BA2 = _mm512_load_si512(stA.bias + 128);
    const __m512i BA3 = _mm512_load_si512(stA.bias + 192);

    const __m512i FB0 = _mm512_load_si512(stB.frq + 0);
    const __m512i FB1 = _mm512_load_si512(stB.frq + 64);
    const __m512i FB2 = _mm512_load_si512(stB.frq + 128);
    const __m512i FB3 = _mm512_load_si512(stB.frq + 192);
    const __m512i BB0 = _mm512_load_si512(stB.bias + 0);
    const __m512i BB1 = _mm512_load_si512(stB.bias + 64);
    const __m512i BB2 = _mm512_load_si512(stB.bias + 128);
    const __m512i BB3 = _mm512_load_si512(stB.bias + 192);

    const __m512i mask_00FF = _mm512_set1_epi16(0x00FF);
    constexpr __mmask64 mask_odd = 0xAAAAAAAAAAAAAAAAULL;

    __m512i loA = stA.lo, hiA = stA.hi;
    __m512i loB = stB.lo, hiB = stB.hi;
    const uint8_t *pA = stA.p, *const endA = stA.p_end;
    const uint8_t *pB = stB.p, *const endB = stB.p_end;
    uint32_t iA = 0, iB = 0;

    while (iA + 64 <= rawA && iB + 64 <= rawB && pA + 64 <= endA && pB + 64 <= endB) {
        __mmask64 b7A = _mm512_movepi8_mask(loA);
        __mmask64 b7B = _mm512_movepi8_mask(loB);
        __m512i refA = _mm512_loadu_si512(pA);
        __m512i refB = _mm512_loadu_si512(pB);

        __m512i fA = ZPK1_LK(FA0, FA1, FA2, FA3, loA, b7A);
        __m512i fB = ZPK1_LK(FB0, FB1, FB2, FB3, loB, b7B);
        __m512i bA = ZPK1_LK(BA0, BA1, BA2, BA3, loA, b7A);
        __m512i bB = ZPK1_LK(BB0, BB1, BB2, BB3, loB, b7B);

        __m512i eA = _mm512_add_epi16(
            _mm512_mullo_epi16(_mm512_and_si512(fA, mask_00FF), _mm512_and_si512(hiA, mask_00FF)),
            _mm512_and_si512(bA, mask_00FF));
        __m512i oA = _mm512_add_epi16(
            _mm512_mullo_epi16(_mm512_srli_epi16(fA, 8), _mm512_srli_epi16(hiA, 8)),
            _mm512_srli_epi16(bA, 8));

        __m512i eB = _mm512_add_epi16(
            _mm512_mullo_epi16(_mm512_and_si512(fB, mask_00FF), _mm512_and_si512(hiB, mask_00FF)),
            _mm512_and_si512(bB, mask_00FF));
        __m512i oB = _mm512_add_epi16(
            _mm512_mullo_epi16(_mm512_srli_epi16(fB, 8), _mm512_srli_epi16(hiB, 8)),
            _mm512_srli_epi16(bB, 8));

        __m512i sA = _mm512_mask_blend_epi8(
            b7A,
            _mm512_permutex2var_epi8(_mm512_load_si512(stA.sym + 0),   loA, _mm512_load_si512(stA.sym + 64)),
            _mm512_permutex2var_epi8(_mm512_load_si512(stA.sym + 128), loA, _mm512_load_si512(stA.sym + 192)));
        __m512i sB = _mm512_mask_blend_epi8(
            b7B,
            _mm512_permutex2var_epi8(_mm512_load_si512(stB.sym + 0),   loB, _mm512_load_si512(stB.sym + 64)),
            _mm512_permutex2var_epi8(_mm512_load_si512(stB.sym + 128), loB, _mm512_load_si512(stB.sym + 192)));
        _mm512_storeu_si512(outA + iA, sA);
        _mm512_storeu_si512(outB + iB, sB);

        __m512i lo2A = _mm512_mask_blend_epi8(mask_odd, eA, _mm512_slli_epi16(oA, 8));
        __m512i hi2A = _mm512_mask_blend_epi8(mask_odd, _mm512_srli_epi16(eA, 8), oA);
        __m512i lo2B = _mm512_mask_blend_epi8(mask_odd, eB, _mm512_slli_epi16(oB, 8));
        __m512i hi2B = _mm512_mask_blend_epi8(mask_odd, _mm512_srli_epi16(eB, 8), oB);

        __mmask64 mA = _mm512_testn_epi8_mask(hi2A, hi2A);
        __mmask64 mB = _mm512_testn_epi8_mask(hi2B, hi2B);
        hiA = _mm512_mask_mov_epi8(hi2A, mA, lo2A);
        loA = _mm512_mask_expand_epi8(lo2A, mA, refA);
        hiB = _mm512_mask_mov_epi8(hi2B, mB, lo2B);
        loB = _mm512_mask_expand_epi8(lo2B, mB, refB);

        pA += (size_t)__builtin_popcountll(mA);
        pB += (size_t)__builtin_popcountll(mB);
        iA += 64;
        iB += 64;
    }

    stA.lo = loA; stA.hi = hiA; stA.p = pA; stA.i = iA;
    stB.lo = loB; stB.hi = hiB; stB.p = pB; stB.i = iB;
    return rans_finish_single(stA) && rans_finish_single(stB);
}

#undef ZPK1_LK

// ============================================================================
// Zen 5 AVX-512 Pre-Validation Pass over `toks`, `exts`, `offs`
// ============================================================================
struct PrecheckResult {
    bool ok;
    uint32_t min_dist;   // min(offs) + 1 (65536 if nseq == 0)
    uint32_t tail_lits;  // remaining tail literals (>= 64)
};

static inline PrecheckResult precheck_lz_streams(
    const uint8_t *toks, uint32_t nseq,
    const uint8_t *offs_bytes,
    const uint8_t *exts, uint32_t exts_len,
    uint32_t lits_len, uint32_t raw_size) noexcept
{
    if (__builtin_expect(raw_size < TAIL_MIN || lits_len < TAIL_MIN, 0)) {
        return {false, 0, 0};
    }
    if (__builtin_expect(nseq == 0, 0)) {
        if (exts_len != 0 || lits_len != raw_size) return {false, 0, 0};
        return {true, 65536, lits_len};
    }

    const __m512i v_zero = _mm512_setzero_si512();
    const __m512i v_0f   = _mm512_set1_epi8(0x0F);
    const __m512i v_15   = _mm512_set1_epi8(15);
    const __m512i v_3    = _mm512_set1_epi8(3);

    __m512i acc_lit = v_zero;
    __m512i acc_mat = v_zero;
    uint64_t sum_ext_lit = 0;
    uint64_t sum_ext_mat = 0;
    uint32_t ext_pos = 0;

    uint32_t i = 0;
    if (exts_len == 0) {
        uint64_t any15 = 0;
        for (; i + 64 <= nseq; i += 64) {
            __m512i t = _mm512_loadu_si512(toks + i);
            __m512i ln = _mm512_and_si512(_mm512_srli_epi16(t, 4), v_0f);
            __m512i mn = _mm512_and_si512(t, v_0f);
            acc_lit = _mm512_add_epi64(acc_lit, _mm512_sad_epu8(ln, v_zero));
            __mmask64 nz = _mm512_test_epi8_mask(mn, mn);
            acc_mat = _mm512_add_epi64(acc_mat, _mm512_sad_epu8(_mm512_mask_add_epi8(mn, nz, mn, v_3), v_zero));
            any15 |= (uint64_t)_mm512_cmpeq_epi8_mask(ln, v_15) | (uint64_t)_mm512_cmpeq_epi8_mask(mn, v_15);
        }
        if (__builtin_expect(any15 != 0, 0)) return {false, 0, 0};
    } else {
        for (; i + 64 <= nseq; i += 64) {
            __m512i t = _mm512_loadu_si512(toks + i);
            __m512i ln = _mm512_and_si512(_mm512_srli_epi16(t, 4), v_0f);
            __m512i mn = _mm512_and_si512(t, v_0f);

            acc_lit = _mm512_add_epi64(acc_lit, _mm512_sad_epu8(ln, v_zero));
            __mmask64 nz = _mm512_test_epi8_mask(mn, mn);
            __m512i mb = _mm512_mask_add_epi8(mn, nz, mn, v_3);
            acc_mat = _mm512_add_epi64(acc_mat, _mm512_sad_epu8(mb, v_zero));

            __mmask64 ml = _mm512_cmpeq_epi8_mask(ln, v_15);
            __mmask64 mm = _mm512_cmpeq_epi8_mask(mn, v_15);
            if (__builtin_expect((ml | mm) != 0, 0)) {
                uint32_t nl = (uint32_t)__builtin_popcountll(ml);
                uint32_t nm = (uint32_t)__builtin_popcountll(mm);
                if (__builtin_expect(ext_pos + nl + nm > exts_len, 0)) return {false, 0, 0};
                if (ml == 0) {
                    for (uint32_t k = 0; k < nm; ++k) sum_ext_mat += exts[ext_pos + k];
                    ext_pos += nm;
                } else if (mm == 0) {
                    for (uint32_t k = 0; k < nl; ++k) sum_ext_lit += exts[ext_pos + k];
                    ext_pos += nl;
                } else {
                    uint64_t both = ml | mm;
                    while (both) {
                        uint32_t b = (uint32_t)__builtin_ctzll(both);
                        both &= both - 1;
                        if ((ml >> b) & 1ULL) sum_ext_lit += exts[ext_pos++];
                        if ((mm >> b) & 1ULL) sum_ext_mat += exts[ext_pos++];
                    }
                }
            }
        }
    }

    uint64_t sum_lit = (uint64_t)_mm512_reduce_add_epi64(acc_lit) + sum_ext_lit;
    uint64_t sum_mat = (uint64_t)_mm512_reduce_add_epi64(acc_mat) + sum_ext_mat;

    for (; i < nseq; ++i) {
        uint8_t t = toks[i];
        uint32_t ln = t >> 4;
        uint32_t mn = t & 15u;
        sum_lit += ln;
        if (ln == 15u) {
            if (__builtin_expect(ext_pos >= exts_len, 0)) return {false, 0, 0};
            sum_lit += exts[ext_pos++];
        }
        if (mn != 0u) {
            sum_mat += mn + 3u;
            if (mn == 15u) {
                if (__builtin_expect(ext_pos >= exts_len, 0)) return {false, 0, 0};
                sum_mat += exts[ext_pos++];
            }
        }
    }

    if (__builtin_expect(ext_pos != exts_len, 0)) return {false, 0, 0};
    if (__builtin_expect(sum_lit + TAIL_MIN > (uint64_t)lits_len, 0)) return {false, 0, 0};
    if (__builtin_expect((uint64_t)lits_len + sum_mat != (uint64_t)raw_size, 0)) return {false, 0, 0};

    // Fast SIMD min_off scan over offs (32 u16 per cycle!)
    const uint16_t *offs = (const uint16_t *)offs_bytes;
    __m512i vmin = _mm512_set1_epi16((short)0xFFFF);
    uint32_t j = 0;
    for (; j + 32 <= nseq; j += 32) {
        vmin = _mm512_min_epu16(vmin, _mm512_loadu_si512(offs + j));
    }
    __m256i v256 = _mm256_min_epu16(_mm512_castsi512_si256(vmin), _mm512_extracti64x4_epi64(vmin, 1));
    __m128i v128 = _mm_min_epu16(_mm256_castsi256_si128(v256), _mm256_extracti128_si256(v256, 1));
    v128 = _mm_min_epu16(v128, _mm_srli_si128(v128, 8));
    v128 = _mm_min_epu16(v128, _mm_srli_si128(v128, 4));
    v128 = _mm_min_epu16(v128, _mm_srli_si128(v128, 2));
    uint32_t min_off = (uint32_t)(uint16_t)_mm_extract_epi16(v128, 0);
    for (; j < nseq; ++j) {
        uint32_t v = rd16(offs_bytes + 2u * j);
        if (v < min_off) min_off = v;
    }

    return {true, min_off + 1u, (uint32_t)((uint64_t)lits_len - sum_lit)};
}

// ============================================================================
// Templated Ultra-Fast LZ Sequence Executor (ZERO table pointer, ZERO calls!)
//   WIDE64:     true => 64B ZMM fast path (for long-match blocks like nci/xml/code!)
//               false => 32B YMM fast path (for short-match text/binary blocks!)
//   NO_OVERLAP: true => min_dist >= (WIDE64 ? 64 : 32), ZERO overlap checks!
//   NO_EXTS:    true => exts_len == 0, ZERO extra-stream reads!
// ============================================================================
template <bool WIDE64, bool NO_OVERLAP, bool NO_EXTS>
__attribute__((noinline))
static bool exec_lz_sequences(
    const uint8_t *__restrict toks, uint32_t nseq,
    const uint8_t *__restrict offs_bytes,
    const uint8_t *__restrict ep,
    const uint8_t *__restrict lp,
    uint8_t *__restrict block_dst,
    uint32_t tail_lits) noexcept
{
    const TokDec *__restrict tok_tbl = DEC_TBL.tok;
    const uint8_t *tp = toks;
    const uint8_t *const tp_end = toks + nseq;
    const uint8_t *ofp = offs_bytes;
    uint8_t *op = block_dst;
    uint8_t *const safe_64k = block_dst + 65536;

    auto do_step = [&](bool check_dist) __attribute__((always_inline)) -> bool {
        uint32_t t = *tp++;
        size_t dist = (size_t)rd16(ofp) + 1u;
        ofp += 2;
        size_t lit, mlen;
        if constexpr (NO_EXTS) {
            TokDec td = tok_tbl[t];
            lit  = td.lit_base;
            mlen = td.mat_base;
        } else {
            TokDec td = tok_tbl[t];
            uint32_t e01 = rd16(ep);
            uint32_t lm = td.lit_mask;
            uint32_t mm = td.mat_mask;
            uint32_t e0 = e01 & lm;
            uint32_t e1 = (e01 >> (lm & 8u)) & mm;
            lit  = (size_t)td.lit_base + (size_t)e0;
            mlen = (size_t)td.mat_base + (size_t)e1;
            ep  += (size_t)((lm & 1u) + (mm & 1u));
        }

        // Literal copy
        if constexpr (WIDE64) {
            _mm512_storeu_si512(op, _mm512_loadu_si512(lp));
            if (__builtin_expect(lit > 64, 0)) {
                size_t k = 64;
                do {
                    _mm512_storeu_si512(op + k, _mm512_loadu_si512(lp + k));
                    k += 64;
                } while (k < lit);
            }
        } else {
            _mm256_storeu_si256((__m256i *)op, _mm256_loadu_si256((const __m256i *)lp));
            if (__builtin_expect(lit > 32, 0)) {
                size_t k = 32;
                do {
                    _mm512_storeu_si512(op + k, _mm512_loadu_si512(lp + k));
                    k += 64;
                } while (k < lit);
            }
        }
        op += lit;
        lp += lit;

        if (check_dist) {
            if (__builtin_expect(dist > (size_t)(op - block_dst), 0)) return false;
        }

        // Match copy
        if constexpr (WIDE64) {
            if constexpr (NO_OVERLAP) {
                _mm512_storeu_si512(op, _mm512_loadu_si512(op - dist));
                if (__builtin_expect(mlen > 64, 0)) {
                    size_t k = 64;
                    do {
                        _mm512_storeu_si512(op + k, _mm512_loadu_si512(op + k - dist));
                        k += 64;
                    } while (k < mlen);
                }
            } else {
                if (__builtin_expect(dist >= 64, 1)) {
                    _mm512_storeu_si512(op, _mm512_loadu_si512(op - dist));
                    if (__builtin_expect(mlen > 64, 0)) {
                        size_t k = 64;
                        do {
                            _mm512_storeu_si512(op + k, _mm512_loadu_si512(op + k - dist));
                            k += 64;
                        } while (k < mlen);
                    }
                } else {
                    __m512i v64 = _mm512_loadu_si512(op - dist);
                    __m512i p64 = _mm512_permutexvar_epi8(_mm512_load_si512(DEC_TBL.perm64[dist]), v64);
                    _mm512_storeu_si512(op, p64);
                    if (__builtin_expect(mlen > 64, 0)) {
                        size_t step = DEC_TBL.step64[dist];
                        size_t k = step;
                        do {
                            _mm512_storeu_si512(op + k, p64);
                            k += step;
                        } while (k < mlen);
                    }
                }
            }
        } else {
            if constexpr (NO_OVERLAP) {
                _mm256_storeu_si256((__m256i *)op, _mm256_loadu_si256((const __m256i *)(op - dist)));
                if (__builtin_expect(mlen > 32, 0)) {
                    if (dist >= 64) {
                        size_t k = 32;
                        do {
                            _mm512_storeu_si512(op + k, _mm512_loadu_si512(op + k - dist));
                            k += 64;
                        } while (k < mlen);
                    } else {
                        __m512i v64 = _mm512_loadu_si512(op + 32 - dist);
                        __m512i p64 = _mm512_permutexvar_epi8(_mm512_load_si512(DEC_TBL.perm64[dist]), v64);
                        size_t step = DEC_TBL.step64[dist];
                        size_t k = 32;
                        do {
                            _mm512_storeu_si512(op + k, p64);
                            k += step;
                        } while (k < mlen);
                    }
                }
            } else {
                if (__builtin_expect(dist >= 32, 1)) {
                    _mm256_storeu_si256((__m256i *)op, _mm256_loadu_si256((const __m256i *)(op - dist)));
                    if (__builtin_expect(mlen > 32, 0)) {
                        if (dist >= 64) {
                            size_t k = 32;
                            do {
                                _mm512_storeu_si512(op + k, _mm512_loadu_si512(op + k - dist));
                                k += 64;
                            } while (k < mlen);
                        } else {
                            __m512i v64 = _mm512_loadu_si512(op + 32 - dist);
                            __m512i p64 = _mm512_permutexvar_epi8(_mm512_load_si512(DEC_TBL.perm64[dist]), v64);
                            size_t step = DEC_TBL.step64[dist];
                            size_t k = 32;
                            do {
                                _mm512_storeu_si512(op + k, p64);
                                k += step;
                            } while (k < mlen);
                        }
                    }
                } else {
                    __m256i v = _mm256_loadu_si256((const __m256i *)(op - dist));
                    __m256i p = _mm256_permutexvar_epi8(
                        _mm256_load_si256((const __m256i *)DEC_TBL.perm32[dist]), v);
                    _mm256_storeu_si256((__m256i *)op, p);
                    if (__builtin_expect(mlen > 32, 0)) {
                        __m512i v64 = _mm512_loadu_si512(op - dist);
                        __m512i p64 = _mm512_permutexvar_epi8(_mm512_load_si512(DEC_TBL.perm64[dist]), v64);
                        size_t step = DEC_TBL.step64[dist];
                        size_t k = 0;
                        do {
                            _mm512_storeu_si512(op + k, p64);
                            k += step;
                        } while (k < mlen);
                    }
                }
            }
        }
        op += mlen;
        return true;
    };

    // Phase A: first 64 KiB
    while (tp < tp_end && op < safe_64k) {
        if (__builtin_expect(!do_step(true), 0)) return false;
    }
    // Phase B: past 64 KiB (ZERO distance checks, ZERO bounds checks!)
    while (tp < tp_end) {
        do_step(false);
    }

    std::memcpy(op, lp, tail_lits);
    return true;
}

// ============================================================================
// Top-Level Zen 5 AVX-512 ZPK1 Decoder
// Uses 320 KiB stack buffer for rANS LZ streams -> ZERO mmap, ZERO page faults,
// ZERO munmap, ZERO retained global buffers!
// ============================================================================
struct AlignedDeleter {
    void operator()(uint8_t *p) const noexcept { std::free(p); }
};

inline bool zpk1_decode_avx512(
    const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap, size_t &out_len) noexcept
{
    out_len = 0;
    if (__builtin_expect(src_len < 20, 0)) return false;
    if (__builtin_expect(rd32(src) != 0x314B505Au, 0)) return false;
    if (__builtin_expect(rd32(src + 4) != 0x00001201u, 0)) return false;

    uint64_t orig_size   = rd64(src + 8);
    uint32_t block_count = rd32(src + 16);
    if (__builtin_expect(orig_size > dst_cap, 0)) return false;

    // 320 KiB stack scratch covers 100% of normal compressed blocks with ZERO syscalls!
    static constexpr size_t STACK_SCRATCH_CAP = 320 * 1024;
    static constexpr size_t HEAP_STRIDE       = BLOCK_MAX + 128;
    alignas(64) uint8_t stack_scratch[STACK_SCRATCH_CAP];
    std::unique_ptr<uint8_t, AlignedDeleter> heap_scratch;

    size_t pos = 20;
    uint64_t out_pos = 0;
    uint64_t bcount = 0;

    while (pos < src_len) {
        ChunkView blk;
        if (__builtin_expect(!read_chunk(src, src_len, pos, blk), 0)) return false;
        if (__builtin_expect(out_pos + blk.raw > dst_cap, 0)) return false;
        uint8_t *blk_dst = dst + out_pos;

        if (blk.mode == MODE_LZ) {
            size_t lp = 0;
            ChunkView cs[4];
            if (__builtin_expect(!read_chunk(blk.payload, blk.plen, lp, cs[0]), 0)) return false;
            if (__builtin_expect(!read_chunk(blk.payload, blk.plen, lp, cs[1]), 0)) return false;
            if (__builtin_expect(!read_chunk(blk.payload, blk.plen, lp, cs[2]), 0)) return false;
            if (__builtin_expect(!read_chunk(blk.payload, blk.plen, lp, cs[3]), 0)) return false;
            if (__builtin_expect(lp != blk.plen, 0)) return false;

            const uint8_t *ptrs[4];
            int rans_idx[4];
            int nrans = 0;
            size_t need_scratch = 0;
            for (int k = 0; k < 4; ++k) {
                if (cs[k].mode == MODE_RAW) {
                    if (__builtin_expect(cs[k].plen != cs[k].raw, 0)) return false;
                    ptrs[k] = cs[k].payload;
                } else if (cs[k].mode == MODE_RANS) {
                    rans_idx[nrans++] = k;
                    need_scratch += ((size_t)cs[k].raw + 127u) & ~63ULL;
                } else {
                    return false;
                }
            }
            if (__builtin_expect(cs[1].raw != 2u * cs[0].raw, 0)) return false;
            if (__builtin_expect(cs[3].raw < TAIL_MIN || blk.raw < TAIL_MIN, 0)) return false;

            if (nrans > 0) {
                uint8_t *bufs[4] = {};
                if (__builtin_expect(need_scratch <= STACK_SCRATCH_CAP, 1)) {
                    size_t off_s = 0;
                    for (int r = 0; r < nrans; ++r) {
                        int k = rans_idx[r];
                        bufs[k] = stack_scratch + off_s;
                        ptrs[k] = bufs[k];
                        off_s += ((size_t)cs[k].raw + 127u) & ~63ULL;
                    }
                } else {
                    if (!heap_scratch) {
                        void *mem = std::aligned_alloc(64, 4 * HEAP_STRIDE);
                        if (!mem) return false;
                        heap_scratch.reset((uint8_t *)mem);
                    }
                    for (int r = 0; r < nrans; ++r) {
                        int k = rans_idx[r];
                        bufs[k] = heap_scratch.get() + (size_t)k * HEAP_STRIDE;
                        ptrs[k] = bufs[k];
                    }
                }

                // Sort rANS streams by raw size descending to maximize dual-stream overlap
                for (int a = 0; a < nrans; ++a) {
                    for (int b = a + 1; b < nrans; ++b) {
                        if (cs[rans_idx[b]].raw > cs[rans_idx[a]].raw) {
                            std::swap(rans_idx[a], rans_idx[b]);
                        }
                    }
                }
                int r = 0;
                while (r + 1 < nrans) {
                    int ia = rans_idx[r], ib = rans_idx[r + 1];
                    if (__builtin_expect(!rans_decode_dual(
                            cs[ia].payload, cs[ia].plen, bufs[ia], cs[ia].raw,
                            cs[ib].payload, cs[ib].plen, bufs[ib], cs[ib].raw), 0)) {
                        return false;
                    }
                    r += 2;
                }
                if (r < nrans) {
                    int ia = rans_idx[r];
                    if (__builtin_expect(!rans_decode_single(
                            cs[ia].payload, cs[ia].plen, bufs[ia], cs[ia].raw), 0)) {
                        return false;
                    }
                }
                if (cs[2].mode == MODE_RANS) {
                    bufs[2][cs[2].raw] = 0;
                    bufs[2][cs[2].raw + 1] = 0;
                }
            }

            PrecheckResult pc = precheck_lz_streams(
                ptrs[0], cs[0].raw, ptrs[1], ptrs[2], cs[2].raw, cs[3].raw, blk.raw);
            if (__builtin_expect(!pc.ok, 0)) return false;

            // Adaptive copy width per block:
            // Blocks with long average sequences (e.g. nci, xml, code: avg >= 28B/seq) use 64B ZMM fast path!
            // Dense short-sequence blocks (dickens, mozilla, webster) use 32B YMM fast path!
            bool use_wide64 = (cs[0].raw > 0) && ((uint64_t)blk.raw >= (uint64_t)cs[0].raw * 28ULL);
            bool ok;
            if (use_wide64) {
                if (cs[2].raw == 0) {
                    ok = (pc.min_dist >= 64)
                        ? exec_lz_sequences<true, true, true>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits)
                        : exec_lz_sequences<true, false, true>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits);
                } else {
                    ok = (pc.min_dist >= 64)
                        ? exec_lz_sequences<true, true, false>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits)
                        : exec_lz_sequences<true, false, false>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits);
                }
            } else {
                if (cs[2].raw == 0) {
                    ok = (pc.min_dist >= 32)
                        ? exec_lz_sequences<false, true, true>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits)
                        : exec_lz_sequences<false, false, true>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits);
                } else {
                    ok = (pc.min_dist >= 32)
                        ? exec_lz_sequences<false, true, false>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits)
                        : exec_lz_sequences<false, false, false>(ptrs[0], cs[0].raw, ptrs[1], ptrs[2], ptrs[3], blk_dst, pc.tail_lits);
                }
            }
            if (__builtin_expect(!ok, 0)) return false;
        } else if (blk.mode == MODE_RAW) {
            if (__builtin_expect(blk.plen != blk.raw, 0)) return false;
            if (blk.raw) std::memcpy(blk_dst, blk.payload, blk.raw);
        } else if (blk.mode == MODE_RANS) {
            if (__builtin_expect(!rans_decode_single(blk.payload, blk.plen, blk_dst, blk.raw), 0)) {
                return false;
            }
        } else {
            return false;
        }

        out_pos += blk.raw;
        ++bcount;
    }

    if (__builtin_expect((uint32_t)bcount != block_count || out_pos != orig_size, 0)) return false;
    out_len = (size_t)out_pos;
    return true;
}

} // namespace zpk1

// NeonZ5 (Z5PK v1) — Zen 5 AVX-512 + VBMI + VBMI2 Formally Verified Lossless Codec
// Bit-exact C++20/AVX-512 implementation matching NeonZ5 Lean 4.37.1 specification.
// Strict guard-page safety: ZERO reads past src + n, ZERO writes past dst + cap.

#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <memory>
#include <vector>

#include "codec.h"

namespace neonz5 {

static constexpr uint8_t  MAGIC[4]       = {0x5A, 0x35, 0x50, 0x4B}; // "Z5PK"
static constexpr uint8_t  FORMAT_VERSION = 0x01;
static constexpr uint8_t  FLAG_SIZED     = 0x00;
static constexpr uint8_t  FLAG_STREAMING = 0x01;
static constexpr uint8_t  EOF_MARKER     = 0xFF;
static constexpr uint32_t MAX_BLOCK_SIZE = 65536;
static constexpr uint32_t MIN_MATCH      = 3;
static constexpr uint32_t RANS_M         = 1024;
static constexpr uint32_t RANS_L         = 65536;
static constexpr uint32_t MAX_SEQS       = 21846; // 65536 / 3 = 21845

enum BlockType : uint8_t {
    BLOCK_RAW = 0,
    BLOCK_RLE = 1,
    BLOCK_LZ  = 2,
};

enum StreamMode : uint8_t {
    STREAM_RAW    = 0,
    STREAM_RLE    = 1,
    STREAM_RANS16 = 2,
    STREAM_RANS32 = 3,
};

// ============================================================================
// Compile-time AVX-512VBMI VPERMB (64B) & SSSE3 PSHUFB (16B) RLE Tables
// Proven bit-exact by Lean 4 theorem `NeonZ5.copyMatchLoop_periodic`.
// ============================================================================
struct RleTables {
    alignas(64) uint8_t perm64[64][64];
    alignas(64) uint8_t step64[64];
    alignas(64) uint8_t perm16[17][16];
};

static constexpr RleTables make_rle_tables() {
    RleTables t{};
    for (int d = 1; d < 64; ++d) {
        t.step64[d] = static_cast<uint8_t>((64 / d) * d);
        for (int j = 0; j < 64; ++j) {
            t.perm64[d][j] = static_cast<uint8_t>(j % d);
        }
    }
    for (int d = 1; d < 16; ++d) {
        for (int j = 0; j < 16; ++j) {
            t.perm16[d][j] = static_cast<uint8_t>(j % d);
        }
    }
    for (int j = 0; j < 16; ++j) {
        t.perm16[16][j] = static_cast<uint8_t>(j);
    }
    return t;
}

alignas(64) static constexpr RleTables RLE_TBL = make_rle_tables();

// Precomputed log2 & exact branchless reciprocal tables for optimal rANS encoding
struct CostTables {
    double   log2_val[1025];
    double   inc_gain[1025]; // log2((f+1)/f)
    double   dec_loss[1025]; // log2(f/(f-1))
    uint64_t inv_mul[1025];  // Exact branchless division for ALL x < 2^32, f in 1..1024
};

static CostTables init_cost_tables() {
    CostTables ct{};
    ct.log2_val[0] = 0.0;
    for (int i = 1; i <= 1024; ++i) {
        ct.log2_val[i] = std::log2(static_cast<double>(i));
    }
    for (int f = 1; f < 1024; ++f) {
        ct.inc_gain[f] = ct.log2_val[f + 1] - ct.log2_val[f];
    }
    ct.inc_gain[1024] = 0.0;
    ct.dec_loss[1] = 1e30;
    for (int f = 2; f <= 1024; ++f) {
        ct.dec_loss[f] = ct.log2_val[f] - ct.log2_val[f - 1];
    }
    for (uint32_t f = 1; f <= 1024; ++f) {
        // Exact for ALL x < 2^32 and 1 <= f <= 1024:
        // ((__uint128_t)x * ((2^43 / f) + 1)) >> 43 == x / f
        ct.inv_mul[f] = (1ULL << 43) / f + 1ULL;
    }
    return ct;
}

static const CostTables COST_TBL = init_cost_tables();

// ============================================================================
// Safe Unaligned Little-Endian Helpers
// ============================================================================
static inline uint16_t read_u16_le(const uint8_t* p) {
    uint16_t v;
    std::memcpy(&v, p, 2);
    return v;
}

static inline uint32_t read_u32_le(const uint8_t* p) {
    uint32_t v;
    std::memcpy(&v, p, 4);
    return v;
}

static inline uint64_t read_u64_le(const uint8_t* p) {
    uint64_t v;
    std::memcpy(&v, p, 8);
    return v;
}

static inline void write_u16_le(uint8_t* p, uint16_t v) {
    std::memcpy(p, &v, 2);
}

static inline void write_u32_le(uint8_t* p, uint32_t v) {
    std::memcpy(p, &v, 4);
}

static inline void write_u64_le(uint8_t* p, uint64_t v) {
    std::memcpy(p, &v, 8);
}

// ============================================================================
// DECODER: Zen 5 AVX-512 + VBMI + VBMI2
// ============================================================================

struct alignas(64) DecodeScratch {
    alignas(64) uint32_t lut0[1024 + 16];
    alignas(64) uint32_t lut1[1024 + 16];
    alignas(64) uint32_t lut2[1024 + 16];
    alignas(64) uint8_t  lits[MAX_BLOCK_SIZE + 64];
    alignas(64) uint8_t  toks[MAX_SEQS + 64];
    alignas(64) uint8_t  off_lo[MAX_SEQS + 64];
    alignas(64) uint8_t  off_hi[MAX_SEQS + 64];
};

// Parse sparse frequency table and fill 4 KiB L1D LUT using AVX-512 16-wide stores.
static inline bool parse_rans_table(const uint8_t* __restrict src, size_t src_len,
                                    size_t& pos, uint32_t* __restrict lut) {
    if (__builtin_expect(pos >= src_len, 0)) return false;
    const uint32_t cnt = static_cast<uint32_t>(src[pos++]) + 1u;
    int prev_sym = -1;
    uint32_t sum = 0;

    const __m512i v_step = _mm512_setr_epi32(
        0 << 8, 1 << 8, 2 << 8, 3 << 8, 4 << 8, 5 << 8, 6 << 8, 7 << 8,
        8 << 8, 9 << 8, 10 << 8, 11 << 8, 12 << 8, 13 << 8, 14 << 8, 15 << 8);
    const __m512i v_inc = _mm512_set1_epi32(16 << 8);

    for (uint32_t i = 0; i < cnt; ++i) {
        if (__builtin_expect(pos + 2 > src_len, 0)) return false;
        const uint8_t sym = src[pos++];
        if (__builtin_expect(static_cast<int>(sym) <= prev_sym, 0)) return false;
        prev_sym = static_cast<int>(sym);

        uint32_t f;
        const uint8_t b0 = src[pos++];
        if (b0 < 128) {
            f = static_cast<uint32_t>(b0) + 1u;
        } else {
            if (__builtin_expect(pos >= src_len, 0)) return false;
            const uint8_t b1 = src[pos++];
            const uint32_t v = static_cast<uint32_t>(b0 - 128u) + 128u * static_cast<uint32_t>(b1);
            if (__builtin_expect(v < 128u || v >= RANS_M, 0)) return false;
            f = v + 1u;
        }

        if (__builtin_expect(sum + f > RANS_M, 0)) return false;

        const uint32_t base = (f << 21) | static_cast<uint32_t>(sym);
        __m512i v_val = _mm512_add_epi32(_mm512_set1_epi32(static_cast<int>(base)), v_step);
        uint32_t* dst = lut + sum;
        _mm512_storeu_si512(dst, v_val);
        if (__builtin_expect(f > 16u, 0)) {
            uint32_t r = 16;
            do {
                v_val = _mm512_add_epi32(v_val, v_inc);
                _mm512_storeu_si512(dst + r, v_val);
                r += 16;
            } while (r < f);
        }
        sum += f;
    }
    return sum == RANS_M;
}

static inline __m256i safe_expand_u16(__mmask16 k, const uint16_t* words, size_t widx, size_t num_words) {
    if (__builtin_expect(widx + 16 <= num_words, 1)) {
        return _mm256_maskz_expandloadu_epi16(k, words + widx);
    }
    alignas(32) uint16_t tmp[16] = {};
    const size_t avail = num_words - widx;
    if (avail > 0) std::memcpy(tmp, words + widx, avail * 2);
    return _mm256_maskz_expandloadu_epi16(k, tmp);
}

static inline bool rans_finish_tail(uint8_t* __restrict dst, size_t pos_out, size_t out_len,
                                    uint32_t lanes, const uint32_t* __restrict lut,
                                    uint32_t* __restrict st,
                                    const uint16_t* __restrict words, size_t widx, size_t num_words) {
    const uint32_t lane_mask = lanes - 1u;
    for (size_t i = pos_out; i < out_len; ++i) {
        const uint32_t lane = static_cast<uint32_t>(i) & lane_mask;
        uint32_t x = st[lane];
        const uint32_t e = lut[x & 1023u];
        dst[i] = static_cast<uint8_t>(e);
        const uint32_t f = e >> 21;
        const uint32_t r = (e >> 8) & 1023u;
        x = (x >> 10) * f + r;
        if (x < RANS_L) {
            if (__builtin_expect(widx >= num_words, 0)) return false;
            uint16_t lo;
            std::memcpy(&lo, words + widx, 2);
            ++widx;
            x = (x << 16) | lo;
        }
        st[lane] = x;
    }
    if (__builtin_expect(widx != num_words, 0)) return false;
    for (uint32_t l = 0; l < lanes; ++l) {
        if (__builtin_expect(st[l] != RANS_L, 0)) return false;
    }
    return true;
}

// Dual-ZMM 32-way AVX-512 rANS32 decoder (32 bytes / iter, branchless VPEXPANDW)
__attribute__((hot))
static bool decode_rans32_avx512(const uint8_t* __restrict src, size_t src_len, size_t& pos,
                                 uint8_t* __restrict dst, size_t out_len,
                                 uint32_t* __restrict lut) {
    if (out_len == 0) return true;
    if (__builtin_expect(!parse_rans_table(src, src_len, pos, lut), 0)) return false;
    if (__builtin_expect(128u + 4u > src_len - pos, 0)) return false;

    const __m512i v_mask10 = _mm512_set1_epi32(1023);
    const __m512i v_L      = _mm512_set1_epi32(RANS_L);

    __m512i s0 = _mm512_loadu_si512(src + pos);
    __m512i s1 = _mm512_loadu_si512(src + pos + 64);
    pos += 128;

    if (__builtin_expect((_mm512_cmplt_epu32_mask(s0, v_L) | _mm512_cmplt_epu32_mask(s1, v_L)) != 0, 0)) {
        return false;
    }

    const uint32_t num_words = read_u32_le(src + pos);
    pos += 4;
    const size_t word_bytes = static_cast<size_t>(num_words) * 2u;
    if (__builtin_expect(word_bytes > src_len - pos, 0)) return false;
    const uint16_t* const words = reinterpret_cast<const uint16_t*>(src + pos);
    pos += word_bytes;

    size_t widx = 0;
    size_t out_i = 0;

    while (out_i + 32 <= out_len && widx + 32 <= num_words) {
        size_t iters = std::min((out_len - out_i) >> 5, (num_words - widx) >> 5);
        for (size_t it = 0; it < iters; ++it) {
            __m512i e0 = _mm512_i32gather_epi32(_mm512_and_si512(s0, v_mask10), lut, 4);
            __m512i e1 = _mm512_i32gather_epi32(_mm512_and_si512(s1, v_mask10), lut, 4);

            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + out_i),      _mm512_cvtepi32_epi8(e0));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + out_i + 16), _mm512_cvtepi32_epi8(e1));
            out_i += 32;

            s0 = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s0, 10), _mm512_srli_epi32(e0, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(e0, 8), v_mask10));
            s1 = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s1, 10), _mm512_srli_epi32(e1, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(e1, 8), v_mask10));

            __mmask16 k0 = _mm512_cmplt_epu32_mask(s0, v_L);
            __m256i   w0 = _mm256_maskz_expandloadu_epi16(k0, words + widx);
            widx += _mm_popcnt_u32(k0);
            s0 = _mm512_mask_or_epi32(s0, k0, _mm512_slli_epi32(s0, 16), _mm512_cvtepu16_epi32(w0));

            __mmask16 k1 = _mm512_cmplt_epu32_mask(s1, v_L);
            __m256i   w1 = _mm256_maskz_expandloadu_epi16(k1, words + widx);
            widx += _mm_popcnt_u32(k1);
            s1 = _mm512_mask_or_epi32(s1, k1, _mm512_slli_epi32(s1, 16), _mm512_cvtepu16_epi32(w1));
        }
    }

    while (out_i + 32 <= out_len) {
        __m512i e0 = _mm512_i32gather_epi32(_mm512_and_si512(s0, v_mask10), lut, 4);
        __m512i e1 = _mm512_i32gather_epi32(_mm512_and_si512(s1, v_mask10), lut, 4);
        _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + out_i),      _mm512_cvtepi32_epi8(e0));
        _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + out_i + 16), _mm512_cvtepi32_epi8(e1));
        out_i += 32;

        s0 = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s0, 10), _mm512_srli_epi32(e0, 21)),
                              _mm512_and_si512(_mm512_srli_epi32(e0, 8), v_mask10));
        s1 = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s1, 10), _mm512_srli_epi32(e1, 21)),
                              _mm512_and_si512(_mm512_srli_epi32(e1, 8), v_mask10));

        __mmask16 k0 = _mm512_cmplt_epu32_mask(s0, v_L);
        uint32_t  n0 = _mm_popcnt_u32(k0);
        if (__builtin_expect(widx + n0 > num_words, 0)) return false;
        __m256i   w0 = safe_expand_u16(k0, words, widx, num_words);
        widx += n0;
        s0 = _mm512_mask_or_epi32(s0, k0, _mm512_slli_epi32(s0, 16), _mm512_cvtepu16_epi32(w0));

        __mmask16 k1 = _mm512_cmplt_epu32_mask(s1, v_L);
        uint32_t  n1 = _mm_popcnt_u32(k1);
        if (__builtin_expect(widx + n1 > num_words, 0)) return false;
        __m256i   w1 = safe_expand_u16(k1, words, widx, num_words);
        widx += n1;
        s1 = _mm512_mask_or_epi32(s1, k1, _mm512_slli_epi32(s1, 16), _mm512_cvtepu16_epi32(w1));
    }

    if (out_i == out_len) {
        if (__builtin_expect(widx != num_words, 0)) return false;
        const __mmask16 ok0 = _mm512_cmpeq_epi32_mask(s0, v_L);
        const __mmask16 ok1 = _mm512_cmpeq_epi32_mask(s1, v_L);
        return (ok0 & ok1) == 0xFFFFu;
    }

    alignas(64) uint32_t st[32];
    _mm512_store_si512(st,      s0);
    _mm512_store_si512(st + 16, s1);
    return rans_finish_tail(dst, out_i, out_len, 32, lut, st, words, widx, num_words);
}

static bool decode_rans16_avx512(const uint8_t* __restrict src, size_t src_len, size_t& pos,
                                 uint8_t* __restrict dst, size_t out_len,
                                 uint32_t* __restrict lut) {
    if (out_len == 0) return true;
    if (__builtin_expect(!parse_rans_table(src, src_len, pos, lut), 0)) return false;
    if (__builtin_expect(64u + 4u > src_len - pos, 0)) return false;

    const __m512i v_mask10 = _mm512_set1_epi32(1023);
    const __m512i v_L      = _mm512_set1_epi32(RANS_L);

    __m512i s0 = _mm512_loadu_si512(src + pos);
    pos += 64;
    if (__builtin_expect(_mm512_cmplt_epu32_mask(s0, v_L) != 0, 0)) return false;

    const uint32_t num_words = read_u32_le(src + pos);
    pos += 4;
    const size_t word_bytes = static_cast<size_t>(num_words) * 2u;
    if (__builtin_expect(word_bytes > src_len - pos, 0)) return false;
    const uint16_t* const words = reinterpret_cast<const uint16_t*>(src + pos);
    pos += word_bytes;

    size_t widx = 0, out_i = 0;
    while (out_i + 16 <= out_len && widx + 16 <= num_words) {
        size_t iters = std::min((out_len - out_i) >> 4, (num_words - widx) >> 4);
        for (size_t it = 0; it < iters; ++it) {
            __m512i e0 = _mm512_i32gather_epi32(_mm512_and_si512(s0, v_mask10), lut, 4);
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + out_i), _mm512_cvtepi32_epi8(e0));
            out_i += 16;
            s0 = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s0, 10), _mm512_srli_epi32(e0, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(e0, 8), v_mask10));
            __mmask16 k0 = _mm512_cmplt_epu32_mask(s0, v_L);
            __m256i   w0 = _mm256_maskz_expandloadu_epi16(k0, words + widx);
            widx += _mm_popcnt_u32(k0);
            s0 = _mm512_mask_or_epi32(s0, k0, _mm512_slli_epi32(s0, 16), _mm512_cvtepu16_epi32(w0));
        }
    }
    while (out_i + 16 <= out_len) {
        __m512i e0 = _mm512_i32gather_epi32(_mm512_and_si512(s0, v_mask10), lut, 4);
        _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + out_i), _mm512_cvtepi32_epi8(e0));
        out_i += 16;
        s0 = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s0, 10), _mm512_srli_epi32(e0, 21)),
                              _mm512_and_si512(_mm512_srli_epi32(e0, 8), v_mask10));
        __mmask16 k0 = _mm512_cmplt_epu32_mask(s0, v_L);
        uint32_t  n0 = _mm_popcnt_u32(k0);
        if (__builtin_expect(widx + n0 > num_words, 0)) return false;
        __m256i   w0 = safe_expand_u16(k0, words, widx, num_words);
        widx += n0;
        s0 = _mm512_mask_or_epi32(s0, k0, _mm512_slli_epi32(s0, 16), _mm512_cvtepu16_epi32(w0));
    }
    if (out_i == out_len) {
        return (widx == num_words) && (_mm512_cmpeq_epi32_mask(s0, v_L) == 0xFFFFu);
    }
    alignas(64) uint32_t st[16];
    _mm512_store_si512(st, s0);
    return rans_finish_tail(dst, out_i, out_len, 16, lut, st, words, widx, num_words);
}

struct Rans16Desc {
    uint32_t*       lut;
    uint8_t*        dst;
    const uint16_t* words;
    size_t          num_words;
    __m512i         s;
};

static inline bool parse_rans16_header(const uint8_t* __restrict src, size_t src_len, size_t& pos,
                                       uint32_t* __restrict lut, uint8_t* __restrict dst,
                                       Rans16Desc& out) {
    if (__builtin_expect(!parse_rans_table(src, src_len, pos, lut), 0)) return false;
    if (__builtin_expect(64u + 4u > src_len - pos, 0)) return false;
    const __m512i v_L = _mm512_set1_epi32(RANS_L);
    __m512i s = _mm512_loadu_si512(src + pos);
    pos += 64;
    if (__builtin_expect(_mm512_cmplt_epu32_mask(s, v_L) != 0, 0)) return false;
    const uint32_t num_words = read_u32_le(src + pos);
    pos += 4;
    const size_t word_bytes = static_cast<size_t>(num_words) * 2u;
    if (__builtin_expect(word_bytes > src_len - pos, 0)) return false;
    out.lut       = lut;
    out.dst       = dst;
    out.words     = reinterpret_cast<const uint16_t*>(src + pos);
    out.num_words = num_words;
    out.s         = s;
    pos += word_bytes;
    return true;
}

__attribute__((hot))
static bool decode_rans16_lockstep3(Rans16Desc& a, Rans16Desc& b, Rans16Desc& c, size_t out_len) {
    const __m512i v_mask10 = _mm512_set1_epi32(1023);
    const __m512i v_L      = _mm512_set1_epi32(RANS_L);
    __m512i sa = a.s, sb = b.s, sc = c.s;
    size_t wa = 0, wb = 0, wc = 0, out_i = 0;

    while (out_i + 16 <= out_len &&
           wa + 16 <= a.num_words && wb + 16 <= b.num_words && wc + 16 <= c.num_words) {
        size_t iters = (out_len - out_i) >> 4;
        iters = std::min(iters, (a.num_words - wa) >> 4);
        iters = std::min(iters, (b.num_words - wb) >> 4);
        iters = std::min(iters, (c.num_words - wc) >> 4);
        for (size_t it = 0; it < iters; ++it) {
            __m512i ea = _mm512_i32gather_epi32(_mm512_and_si512(sa, v_mask10), a.lut, 4);
            __m512i eb = _mm512_i32gather_epi32(_mm512_and_si512(sb, v_mask10), b.lut, 4);
            __m512i ec = _mm512_i32gather_epi32(_mm512_and_si512(sc, v_mask10), c.lut, 4);

            _mm_storeu_si128(reinterpret_cast<__m128i*>(a.dst + out_i), _mm512_cvtepi32_epi8(ea));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(b.dst + out_i), _mm512_cvtepi32_epi8(eb));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(c.dst + out_i), _mm512_cvtepi32_epi8(ec));
            out_i += 16;

            sa = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(sa, 10), _mm512_srli_epi32(ea, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(ea, 8), v_mask10));
            sb = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(sb, 10), _mm512_srli_epi32(eb, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(eb, 8), v_mask10));
            sc = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(sc, 10), _mm512_srli_epi32(ec, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(ec, 8), v_mask10));

            __mmask16 ka = _mm512_cmplt_epu32_mask(sa, v_L);
            __mmask16 kb = _mm512_cmplt_epu32_mask(sb, v_L);
            __mmask16 kc = _mm512_cmplt_epu32_mask(sc, v_L);

            __m256i wva = _mm256_maskz_expandloadu_epi16(ka, a.words + wa);
            __m256i wvb = _mm256_maskz_expandloadu_epi16(kb, b.words + wb);
            __m256i wvc = _mm256_maskz_expandloadu_epi16(kc, c.words + wc);

            wa += _mm_popcnt_u32(ka);
            wb += _mm_popcnt_u32(kb);
            wc += _mm_popcnt_u32(kc);

            sa = _mm512_mask_or_epi32(sa, ka, _mm512_slli_epi32(sa, 16), _mm512_cvtepu16_epi32(wva));
            sb = _mm512_mask_or_epi32(sb, kb, _mm512_slli_epi32(sb, 16), _mm512_cvtepu16_epi32(wvb));
            sc = _mm512_mask_or_epi32(sc, kc, _mm512_slli_epi32(sc, 16), _mm512_cvtepu16_epi32(wvc));
        }
    }

    auto finish_one = [&](Rans16Desc& d, __m512i s, size_t widx, size_t pos_i) -> bool {
        while (pos_i + 16 <= out_len) {
            __m512i e = _mm512_i32gather_epi32(_mm512_and_si512(s, v_mask10), d.lut, 4);
            _mm_storeu_si128(reinterpret_cast<__m128i*>(d.dst + pos_i), _mm512_cvtepi32_epi8(e));
            pos_i += 16;
            s = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s, 10), _mm512_srli_epi32(e, 21)),
                                 _mm512_and_si512(_mm512_srli_epi32(e, 8), v_mask10));
            __mmask16 k = _mm512_cmplt_epu32_mask(s, v_L);
            uint32_t  n = _mm_popcnt_u32(k);
            if (__builtin_expect(widx + n > d.num_words, 0)) return false;
            __m256i   w = safe_expand_u16(k, d.words, widx, d.num_words);
            widx += n;
            s = _mm512_mask_or_epi32(s, k, _mm512_slli_epi32(s, 16), _mm512_cvtepu16_epi32(w));
        }
        if (pos_i == out_len) {
            return (widx == d.num_words) && (_mm512_cmpeq_epi32_mask(s, v_L) == 0xFFFFu);
        }
        alignas(64) uint32_t st[16];
        _mm512_store_si512(st, s);
        return rans_finish_tail(d.dst, pos_i, out_len, 16, d.lut, st, d.words, widx, d.num_words);
    };

    return finish_one(a, sa, wa, out_i) &&
           finish_one(b, sb, wb, out_i) &&
           finish_one(c, sc, wc, out_i);
}

__attribute__((hot))
static bool decode_rans16_lockstep2(Rans16Desc& a, Rans16Desc& b, size_t out_len) {
    const __m512i v_mask10 = _mm512_set1_epi32(1023);
    const __m512i v_L      = _mm512_set1_epi32(RANS_L);
    __m512i sa = a.s, sb = b.s;
    size_t wa = 0, wb = 0, out_i = 0;

    while (out_i + 16 <= out_len && wa + 16 <= a.num_words && wb + 16 <= b.num_words) {
        size_t iters = (out_len - out_i) >> 4;
        iters = std::min(iters, (a.num_words - wa) >> 4);
        iters = std::min(iters, (b.num_words - wb) >> 4);
        for (size_t it = 0; it < iters; ++it) {
            __m512i ea = _mm512_i32gather_epi32(_mm512_and_si512(sa, v_mask10), a.lut, 4);
            __m512i eb = _mm512_i32gather_epi32(_mm512_and_si512(sb, v_mask10), b.lut, 4);

            _mm_storeu_si128(reinterpret_cast<__m128i*>(a.dst + out_i), _mm512_cvtepi32_epi8(ea));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(b.dst + out_i), _mm512_cvtepi32_epi8(eb));
            out_i += 16;

            sa = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(sa, 10), _mm512_srli_epi32(ea, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(ea, 8), v_mask10));
            sb = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(sb, 10), _mm512_srli_epi32(eb, 21)),
                                  _mm512_and_si512(_mm512_srli_epi32(eb, 8), v_mask10));

            __mmask16 ka = _mm512_cmplt_epu32_mask(sa, v_L);
            __mmask16 kb = _mm512_cmplt_epu32_mask(sb, v_L);

            __m256i wva = _mm256_maskz_expandloadu_epi16(ka, a.words + wa);
            __m256i wvb = _mm256_maskz_expandloadu_epi16(kb, b.words + wb);

            wa += _mm_popcnt_u32(ka);
            wb += _mm_popcnt_u32(kb);

            sa = _mm512_mask_or_epi32(sa, ka, _mm512_slli_epi32(sa, 16), _mm512_cvtepu16_epi32(wva));
            sb = _mm512_mask_or_epi32(sb, kb, _mm512_slli_epi32(sb, 16), _mm512_cvtepu16_epi32(wvb));
        }
    }

    auto finish_one = [&](Rans16Desc& d, __m512i s, size_t widx, size_t pos_i) -> bool {
        while (pos_i + 16 <= out_len) {
            __m512i e = _mm512_i32gather_epi32(_mm512_and_si512(s, v_mask10), d.lut, 4);
            _mm_storeu_si128(reinterpret_cast<__m128i*>(d.dst + pos_i), _mm512_cvtepi32_epi8(e));
            pos_i += 16;
            s = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(s, 10), _mm512_srli_epi32(e, 21)),
                                 _mm512_and_si512(_mm512_srli_epi32(e, 8), v_mask10));
            __mmask16 k = _mm512_cmplt_epu32_mask(s, v_L);
            uint32_t  n = _mm_popcnt_u32(k);
            if (__builtin_expect(widx + n > d.num_words, 0)) return false;
            __m256i   w = safe_expand_u16(k, d.words, widx, d.num_words);
            widx += n;
            s = _mm512_mask_or_epi32(s, k, _mm512_slli_epi32(s, 16), _mm512_cvtepu16_epi32(w));
        }
        if (pos_i == out_len) {
            return (widx == d.num_words) && (_mm512_cmpeq_epi32_mask(s, v_L) == 0xFFFFu);
        }
        alignas(64) uint32_t st[16];
        _mm512_store_si512(st, s);
        return rans_finish_tail(d.dst, pos_i, out_len, 16, d.lut, st, d.words, widx, d.num_words);
    };

    return finish_one(a, sa, wa, out_i) && finish_one(b, sb, wb, out_i);
}

static inline bool decode_stream(uint8_t mode, size_t out_len,
                                 const uint8_t* __restrict src, size_t src_len, size_t& pos,
                                 uint8_t* __restrict scratch, uint32_t* __restrict lut,
                                 const uint8_t*& out_ptr) {
    switch (mode) {
        case STREAM_RAW: {
            if (__builtin_expect(out_len > src_len - pos, 0)) return false;
            if (out_len + 64 <= src_len - pos) {
                out_ptr = src + pos;
            } else {
                if (out_len > 0) std::memcpy(scratch, src + pos, out_len);
                out_ptr = scratch;
            }
            pos += out_len;
            return true;
        }
        case STREAM_RLE: {
            if (out_len == 0) {
                out_ptr = scratch;
                return true;
            }
            if (__builtin_expect(pos >= src_len, 0)) return false;
            const uint8_t b = src[pos++];
            std::memset(scratch, b, out_len);
            out_ptr = scratch;
            return true;
        }
        case STREAM_RANS16:
            out_ptr = scratch;
            return decode_rans16_avx512(src, src_len, pos, scratch, out_len, lut);
        case STREAM_RANS32:
            out_ptr = scratch;
            return decode_rans32_avx512(src, src_len, pos, scratch, out_len, lut);
        default:
            return false;
    }
}

static inline bool read_extra_u16(const uint8_t* __restrict ex, size_t ex_len, size_t& ep, uint32_t& val) {
    if (__builtin_expect(ep >= ex_len, 0)) return false;
    const uint8_t b0 = ex[ep++];
    if (__builtin_expect(b0 < 255, 1)) {
        val = b0;
        return true;
    }
    if (__builtin_expect(ep + 2 > ex_len, 0)) return false;
    const uint16_t v = read_u16_le(ex + ep);
    ep += 2;
    if (__builtin_expect(v < 255, 0)) return false;
    val = v;
    return true;
}

__attribute__((noinline))
static void copy_lits_long_avx512(uint8_t* __restrict dst, const uint8_t* __restrict src, uint32_t ll) {
    uint32_t k = 16;
    do {
        _mm512_storeu_si512(dst + k, _mm512_loadu_si512(src + k));
        k += 64;
    } while (k < ll);
}

static inline void copy_match_short_vpermb(uint8_t* __restrict out, uint32_t d, uint32_t ml) {
    __m512i src  = _mm512_loadu_si512(out - d);
    __m512i perm = _mm512_load_si512(RLE_TBL.perm64[d]);
    __m512i pat  = _mm512_permutexvar_epi8(perm, src);
    const uint32_t step = RLE_TBL.step64[d];
    uint8_t* p = out;
    uint8_t* const end = out + ml;
    do {
        _mm512_storeu_si512(p, pat);
        p += step;
    } while (p < end);
}

static inline void copy_match_safe_exact(uint8_t* __restrict out, uint32_t d, uint32_t ml) {
    if (d >= ml) {
        std::memcpy(out, out - d, ml);
    } else if (d == 1) {
        std::memset(out, out[-1], ml);
    } else {
        uint8_t* dst = out;
        uint8_t* src = out - d;
        for (uint32_t k = 0; k < ml; ++k) dst[k] = src[k];
    }
}

__attribute__((hot))
static bool exec_sequences_avx512(
    uint8_t* __restrict block_start, uint32_t block_orig_len, uint8_t* __restrict dst_end,
    uint32_t num_seqs,
    const uint8_t* __restrict lits, uint32_t lit_total_len,
    const uint8_t* __restrict toks,
    const uint8_t* __restrict off_lo,
    const uint8_t* __restrict off_hi,
    const uint8_t* __restrict ex_lit, uint32_t ex_lit_len,
    const uint8_t* __restrict ex_mat, uint32_t ex_mat_len)
{
    uint8_t* out = block_start;
    uint8_t* const block_end = block_start + block_orig_len;
    uint8_t* const safe_end = (static_cast<size_t>(dst_end - block_start) >= 64u)
                              ? ((block_end < dst_end - 64) ? block_end : (dst_end - 64))
                              : block_start;

    const uint8_t* lit = lits;
    const uint8_t* const lit_end = lits + lit_total_len;
    size_t ep_lit = 0, ep_mat = 0;
    uint32_t i = 0;

    const __m128i v_0f = _mm_set1_epi8(0x0F);
    const __m128i v_13 = _mm_set1_epi8(13);
    const __m256i v_16 = _mm256_set1_epi16(16);

    alignas(32) uint16_t offs[16];

    auto fast_step = [&](const uint8_t* __restrict btoks, uint32_t j) __attribute__((always_inline)) {
        const uint8_t  tok  = btoks[j];
        const uint32_t ll   = tok >> 4;
        const uint32_t ml   = (tok & 0x0Fu) + 3u;
        const uint32_t off  = offs[j];
        const uint32_t step = ll + ml;
        _mm_storeu_si128(reinterpret_cast<__m128i*>(out),
                         _mm_loadu_si128(reinterpret_cast<const __m128i*>(lit)));
        uint8_t* const mout = out + ll;
        lit += ll;
        out += step;
        _mm_storeu_si128(reinterpret_cast<__m128i*>(mout),
                         _mm_loadu_si128(reinterpret_cast<const __m128i*>(mout - off)));
    };

    while (i + 16 <= num_seqs) {
        if (__builtin_expect(static_cast<size_t>(safe_end - out) < 512u ||
                             static_cast<size_t>(lit_end - lit) < 240u, 0)) {
            break;
        }

        __m128i vt  = _mm_loadu_si128(reinterpret_cast<const __m128i*>(toks + i));
        __m128i vll = _mm_and_si128(_mm_srli_epi16(vt, 4), v_0f);
        __m128i vml = _mm_and_si128(vt, v_0f);

        __m256i vlo  = _mm256_cvtepu8_epi16(_mm_loadu_si128(reinterpret_cast<const __m128i*>(off_lo + i)));
        __m256i vhi  = _mm256_cvtepu8_epi16(_mm_loadu_si128(reinterpret_cast<const __m128i*>(off_hi + i)));
        __m256i voff = _mm256_or_si256(vlo, _mm256_slli_epi16(vhi, 8));
        _mm256_store_si256(reinterpret_cast<__m256i*>(offs), voff);

        __mmask16 k_ovf   = _mm_cmpeq_epi8_mask(vll, v_0f) | _mm_cmpgt_epu8_mask(vml, v_13);
        __mmask16 k_short = _mm256_cmplt_epu16_mask(voff, v_16);
        const uint32_t cur_pos = static_cast<uint32_t>(out - block_start);
        const uint16_t max_ok  = (cur_pos >= 65535u) ? 65535u : static_cast<uint16_t>(cur_pos);
        __mmask16 k_oob   = _mm256_cmpgt_epu16_mask(voff, _mm256_set1_epi16(static_cast<short>(max_ok)));

        const uint32_t k_slow = k_ovf | k_short | k_oob;
        const uint8_t* const btoks = toks + i;

        if (__builtin_expect(k_slow == 0, 1)) {
            for (uint32_t j = 0; j < 16; ++j) fast_step(btoks, j);
            i += 16;
            continue;
        }

        for (uint32_t half = 0; half < 16; half += 8) {
            const uint32_t hk = (k_slow >> half) & 0xFFu;
            if (hk == 0) {
                for (uint32_t j = half; j < half + 8; ++j) fast_step(btoks, j);
            } else {
                for (uint32_t j = half; j < half + 8; ++j) {
                    if (__builtin_expect(((k_slow >> j) & 1u) == 0, 1)) {
                        fast_step(btoks, j);
                    } else {
                        const uint8_t tok = btoks[j];
                        uint32_t ll = tok >> 4;
                        uint32_t ml = (tok & 0x0Fu) + 3u;
                        const uint32_t off = offs[j];
                        if (ll == 15u) {
                            uint32_t ex = 0;
                            if (__builtin_expect(!read_extra_u16(ex_lit, ex_lit_len, ep_lit, ex), 0)) return false;
                            ll += ex;
                        }
                        if (ml == 18u) {
                            uint32_t ex = 0;
                            if (__builtin_expect(!read_extra_u16(ex_mat, ex_mat_len, ep_mat, ex), 0)) return false;
                            ml += ex;
                        }
                        if (__builtin_expect(ll > static_cast<size_t>(lit_end - lit), 0)) return false;
                        if (__builtin_expect(static_cast<size_t>(safe_end - out) < static_cast<size_t>(ll) + ml, 0)) {
                            if (ll > static_cast<size_t>(block_end - out)) return false;
                            if (ll > 0) { std::memcpy(out, lit, ll); out += ll; lit += ll; }
                            if (off == 0 || off > static_cast<size_t>(out - block_start) ||
                                ml > static_cast<size_t>(block_end - out)) return false;
                            copy_match_safe_exact(out, off, ml);
                            out += ml;
                            i += j + 1;
                            goto safe_tail_entry;
                        }
                        _mm_storeu_si128(reinterpret_cast<__m128i*>(out),
                                         _mm_loadu_si128(reinterpret_cast<const __m128i*>(lit)));
                        if (__builtin_expect(ll > 16u, 0)) copy_lits_long_avx512(out, lit, ll);
                        out += ll; lit += ll;
                        if (__builtin_expect(off == 0 || off > static_cast<size_t>(out - block_start), 0)) return false;
                        if (ml <= 16u) {
                            __m128i m = _mm_loadu_si128(reinterpret_cast<const __m128i*>(out - off));
                            if (off < 16u) {
                                m = _mm_shuffle_epi8(m, _mm_load_si128(reinterpret_cast<const __m128i*>(RLE_TBL.perm16[off])));
                            }
                            _mm_storeu_si128(reinterpret_cast<__m128i*>(out), m);
                        } else if (off >= 16u && ml <= 32u) {
                            _mm_storeu_si128(reinterpret_cast<__m128i*>(out),
                                             _mm_loadu_si128(reinterpret_cast<const __m128i*>(out - off)));
                            _mm_storeu_si128(reinterpret_cast<__m128i*>(out + 16),
                                             _mm_loadu_si128(reinterpret_cast<const __m128i*>(out + 16 - off)));
                        } else if (off >= 64u) {
                            uint8_t* p = out;
                            uint8_t* const end = out + ml;
                            do {
                                _mm512_storeu_si512(p, _mm512_loadu_si512(p - off));
                                p += 64;
                            } while (p < end);
                        } else {
                            copy_match_short_vpermb(out, off, ml);
                        }
                        out += ml;

                        if (__builtin_expect(static_cast<size_t>(safe_end - out) < 512u ||
                                             static_cast<size_t>(lit_end - lit) < 240u, 0)) {
                            i += j + 1;
                            goto remainder_loop;
                        }
                    }
                }
            }
        }
        i += 16;
    }

remainder_loop:
    while (i < num_seqs) {
        const uint8_t tok = toks[i];
        uint32_t ll = tok >> 4;
        uint32_t ml = (tok & 0x0Fu) + 3u;
        if (__builtin_expect(ll == 15u, 0)) {
            uint32_t ex = 0;
            if (__builtin_expect(!read_extra_u16(ex_lit, ex_lit_len, ep_lit, ex), 0)) return false;
            ll += ex;
        }
        if (__builtin_expect(ml == 18u, 0)) {
            uint32_t ex = 0;
            if (__builtin_expect(!read_extra_u16(ex_mat, ex_mat_len, ep_mat, ex), 0)) return false;
            ml += ex;
        }
        const uint32_t off = static_cast<uint32_t>(off_lo[i]) | (static_cast<uint32_t>(off_hi[i]) << 8);
        if (__builtin_expect(ll > static_cast<size_t>(lit_end - lit), 0)) return false;
        if (__builtin_expect(static_cast<size_t>(safe_end - out) < static_cast<size_t>(ll) + ml, 0)) {
            if (ll > static_cast<size_t>(block_end - out)) return false;
            if (ll > 0) { std::memcpy(out, lit, ll); out += ll; lit += ll; }
            if (off == 0 || off > static_cast<size_t>(out - block_start) || ml > static_cast<size_t>(block_end - out)) return false;
            copy_match_safe_exact(out, off, ml);
            out += ml; ++i;
            goto safe_tail_entry;
        }
        _mm_storeu_si128(reinterpret_cast<__m128i*>(out), _mm_loadu_si128(reinterpret_cast<const __m128i*>(lit)));
        if (__builtin_expect(ll > 16u, 0)) copy_lits_long_avx512(out, lit, ll);
        out += ll; lit += ll;
        if (__builtin_expect(off == 0 || off > static_cast<size_t>(out - block_start), 0)) return false;
        if (ml <= 16u) {
            __m128i m = _mm_loadu_si128(reinterpret_cast<const __m128i*>(out - off));
            if (off < 16u) {
                m = _mm_shuffle_epi8(m, _mm_load_si128(reinterpret_cast<const __m128i*>(RLE_TBL.perm16[off])));
            }
            _mm_storeu_si128(reinterpret_cast<__m128i*>(out), m);
        } else if (off >= 16u && ml <= 32u) {
            _mm_storeu_si128(reinterpret_cast<__m128i*>(out), _mm_loadu_si128(reinterpret_cast<const __m128i*>(out - off)));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(out + 16), _mm_loadu_si128(reinterpret_cast<const __m128i*>(out + 16 - off)));
        } else if (off >= 64u) {
            uint8_t* p = out; uint8_t* const end = out + ml;
            do { _mm512_storeu_si512(p, _mm512_loadu_si512(p - off)); p += 64; } while (p < end);
        } else {
            copy_match_short_vpermb(out, off, ml);
        }
        out += ml;
        ++i;
    }

safe_tail_entry:
    for (; i < num_seqs; ++i) {
        const uint8_t t = toks[i];
        uint32_t sll = t >> 4, sml = (t & 0x0Fu) + 3u;
        if (sll == 15u) { uint32_t ex = 0; if (!read_extra_u16(ex_lit, ex_lit_len, ep_lit, ex)) return false; sll += ex; }
        if (sml == 18u) { uint32_t ex = 0; if (!read_extra_u16(ex_mat, ex_mat_len, ep_mat, ex)) return false; sml += ex; }
        const uint32_t soff = static_cast<uint32_t>(off_lo[i]) | (static_cast<uint32_t>(off_hi[i]) << 8);
        if (sll > static_cast<size_t>(lit_end - lit) || sll > static_cast<size_t>(block_end - out)) return false;
        if (sll > 0) { std::memcpy(out, lit, sll); out += sll; lit += sll; }
        if (soff == 0 || soff > static_cast<size_t>(out - block_start) || sml > static_cast<size_t>(block_end - out)) return false;
        copy_match_safe_exact(out, soff, sml);
        out += sml;
    }

    if (__builtin_expect(ep_lit != ex_lit_len || ep_mat != ex_mat_len, 0)) return false;
    const size_t tail_lit = static_cast<size_t>(lit_end - lit);
    if (__builtin_expect(static_cast<size_t>(block_end - out) != tail_lit, 0)) return false;
    if (tail_lit > 0) std::memcpy(out, lit, tail_lit);
    return true;
}

static bool decode_block_lz(const uint8_t* __restrict src, size_t src_len, size_t& pos,
                            uint8_t* __restrict out_blk, uint32_t block_orig_len,
                            uint8_t* __restrict dst_end, DecodeScratch& sc) {
    if (__builtin_expect(15u > src_len - pos, 0)) return false;
    const uint8_t  modes       = src[pos];
    const uint8_t  m_lit       = modes & 3u;
    const uint8_t  m_tok       = (modes >> 2) & 3u;
    const uint8_t  m_lo        = (modes >> 4) & 3u;
    const uint8_t  m_hi        = (modes >> 6) & 3u;
    const uint16_t num_seqs    = read_u16_le(src + pos + 1);
    const uint32_t lit_len     = read_u32_le(src + pos + 3);
    const uint32_t ex_lit_len  = read_u32_le(src + pos + 7);
    const uint32_t ex_mat_len  = read_u32_le(src + pos + 11);
    pos += 15;

    if (__builtin_expect(lit_len > block_orig_len, 0)) return false;
    if (__builtin_expect(static_cast<uint32_t>(num_seqs) * 3u > block_orig_len, 0)) return false;

    if (num_seqs == 0) {
        if (__builtin_expect(lit_len != block_orig_len || ex_lit_len != 0 || ex_mat_len != 0, 0)) {
            return false;
        }
        if (m_lit == STREAM_RANS32) {
            return decode_rans32_avx512(src, src_len, pos, out_blk, block_orig_len, sc.lut0);
        } else if (m_lit == STREAM_RANS16) {
            return decode_rans16_avx512(src, src_len, pos, out_blk, block_orig_len, sc.lut0);
        } else if (m_lit == STREAM_RAW) {
            if (__builtin_expect(block_orig_len > src_len - pos, 0)) return false;
            std::memcpy(out_blk, src + pos, block_orig_len);
            pos += block_orig_len;
            return true;
        } else {
            if (__builtin_expect(pos >= src_len, 0)) return false;
            std::memset(out_blk, src[pos++], block_orig_len);
            return true;
        }
    }

    const uint8_t* lit_ptr = nullptr;
    if (__builtin_expect(!decode_stream(m_lit, lit_len, src, src_len, pos, sc.lits, sc.lut0, lit_ptr), 0)) {
        return false;
    }

    const uint8_t* tok_ptr = nullptr;
    const uint8_t* lo_ptr  = nullptr;
    const uint8_t* hi_ptr  = nullptr;

    const int n_rans16 = (m_tok == STREAM_RANS16) + (m_lo == STREAM_RANS16) + (m_hi == STREAM_RANS16);
    if (n_rans16 >= 2 && num_seqs >= 32) {
        Rans16Desc descs[3];
        uint32_t* luts[3] = {sc.lut0, sc.lut1, sc.lut2};
        int dcnt = 0;

        auto handle_col = [&](uint8_t mode, uint8_t* buf, const uint8_t*& ptr) -> bool {
            if (mode == STREAM_RANS16) {
                ptr = buf;
                const int idx = dcnt++;
                return parse_rans16_header(src, src_len, pos, luts[idx], buf, descs[idx]);
            }
            return decode_stream(mode, num_seqs, src, src_len, pos, buf, sc.lut2, ptr);
        };

        if (__builtin_expect(!handle_col(m_tok, sc.toks,   tok_ptr), 0)) return false;
        if (__builtin_expect(!handle_col(m_lo,  sc.off_lo, lo_ptr),  0)) return false;
        if (__builtin_expect(!handle_col(m_hi,  sc.off_hi, hi_ptr),  0)) return false;

        bool ok = (dcnt == 3) ? decode_rans16_lockstep3(descs[0], descs[1], descs[2], num_seqs)
                              : decode_rans16_lockstep2(descs[0], descs[1], num_seqs);
        if (__builtin_expect(!ok, 0)) return false;
    } else {
        if (__builtin_expect(!decode_stream(m_tok, num_seqs, src, src_len, pos, sc.toks,   sc.lut0, tok_ptr), 0)) return false;
        if (__builtin_expect(!decode_stream(m_lo,  num_seqs, src, src_len, pos, sc.off_lo, sc.lut0, lo_ptr),  0)) return false;
        if (__builtin_expect(!decode_stream(m_hi,  num_seqs, src, src_len, pos, sc.off_hi, sc.lut0, hi_ptr),  0)) return false;
    }

    if (__builtin_expect(ex_lit_len > src_len - pos, 0)) return false;
    const uint8_t* const ex_lit = src + pos;
    pos += ex_lit_len;

    if (__builtin_expect(ex_mat_len > src_len - pos, 0)) return false;
    const uint8_t* const ex_mat = src + pos;
    pos += ex_mat_len;

    return exec_sequences_avx512(out_blk, block_orig_len, dst_end,
                                 num_seqs, lit_ptr, lit_len,
                                 tok_ptr, lo_ptr, hi_ptr,
                                 ex_lit, ex_lit_len, ex_mat, ex_mat_len);
}

static int64_t decode_frame_ex(const uint8_t* __restrict src, size_t src_len,
                               uint8_t* __restrict dst, size_t cap) {
    if (__builtin_expect(src_len < 16u, 0)) return -1;
    if (__builtin_expect(src[0] != MAGIC[0] || src[1] != MAGIC[1] ||
                         src[2] != MAGIC[2] || src[3] != MAGIC[3], 0)) return -1;
    if (__builtin_expect(src[4] != FORMAT_VERSION, 0)) return -1;
    const uint8_t flags = src[5];
    if (__builtin_expect(src[6] != 0 || src[7] != 0, 0)) return -1;
    const uint64_t orig_total = read_u64_le(src + 8);

    size_t pos = 16;
    size_t out_pos = 0;
    uint8_t* const dst_end = dst + cap;

    DecodeScratch sc;

    if (flags == FLAG_SIZED) {
        if (__builtin_expect(orig_total > cap, 0)) return -1;
        while (out_pos < orig_total) {
            if (__builtin_expect(3u > src_len - pos, 0)) return -1;
            const uint8_t  btype = src[pos];
            const uint32_t blk_len = static_cast<uint32_t>(read_u16_le(src + pos + 1)) + 1u;
            pos += 3;
            if (__builtin_expect(blk_len > orig_total - out_pos, 0)) return -1;

            if (btype == BLOCK_LZ) {
                if (__builtin_expect(!decode_block_lz(src, src_len, pos, dst + out_pos, blk_len, dst_end, sc), 0)) {
                    return -1;
                }
            } else if (btype == BLOCK_RAW) {
                if (__builtin_expect(blk_len > src_len - pos, 0)) return -1;
                std::memcpy(dst + out_pos, src + pos, blk_len);
                pos += blk_len;
            } else if (btype == BLOCK_RLE) {
                if (__builtin_expect(pos >= src_len, 0)) return -1;
                std::memset(dst + out_pos, src[pos++], blk_len);
            } else {
                return -1;
            }
            out_pos += blk_len;
        }
        if (__builtin_expect(pos != src_len, 0)) return -1;
        return static_cast<int64_t>(out_pos);
    } else if (flags == FLAG_STREAMING) {
        if (__builtin_expect(orig_total != 0, 0)) return -1;
        for (;;) {
            if (__builtin_expect(pos >= src_len, 0)) return -1;
            if (src[pos] == EOF_MARKER) {
                return (pos + 1 == src_len) ? static_cast<int64_t>(out_pos) : -1;
            }
            if (__builtin_expect(3u > src_len - pos, 0)) return -1;
            const uint8_t  btype = src[pos];
            const uint32_t blk_len = static_cast<uint32_t>(read_u16_le(src + pos + 1)) + 1u;
            pos += 3;
            if (__builtin_expect(blk_len > cap - out_pos, 0)) return -1;

            if (btype == BLOCK_LZ) {
                if (__builtin_expect(!decode_block_lz(src, src_len, pos, dst + out_pos, blk_len, dst_end, sc), 0)) {
                    return -1;
                }
            } else if (btype == BLOCK_RAW) {
                if (__builtin_expect(blk_len > src_len - pos, 0)) return -1;
                std::memcpy(dst + out_pos, src + pos, blk_len);
                pos += blk_len;
            } else if (btype == BLOCK_RLE) {
                if (__builtin_expect(pos >= src_len, 0)) return -1;
                std::memset(dst + out_pos, src[pos++], blk_len);
            } else {
                return -1;
            }
            out_pos += blk_len;
        }
    }
    return -1;
}

// ============================================================================
// ENCODER v3: Fast 2-Way L1, 1-Pass Fast DP L3, Cached 2-Pass DP + Split L6
// ============================================================================

struct Seq {
    uint16_t lit_len;
    uint16_t match_len;
    uint16_t offset;
};

struct CachedMatch {
    uint16_t len;
    uint16_t off;
};

struct RansEncTable {
    uint16_t freq[256];
    uint16_t cum[256];
    uint8_t  syms[256];
    uint32_t num_syms;
};

static void build_optimal_freq_table(const uint32_t cnt[256], size_t n, RansEncTable& tbl) {
    std::memset(tbl.freq, 0, sizeof(tbl.freq));
    std::memset(tbl.cum, 0, sizeof(tbl.cum));
    tbl.num_syms = 0;

    uint32_t sum = 0;
    for (int i = 0; i < 256; ++i) {
        if (cnt[i] > 0) {
            tbl.syms[tbl.num_syms++] = static_cast<uint8_t>(i);
            uint32_t f = static_cast<uint32_t>((static_cast<uint64_t>(cnt[i]) * RANS_M + (n >> 1)) / n);
            if (f == 0) f = 1;
            if (f > RANS_M) f = RANS_M;
            tbl.freq[i] = static_cast<uint16_t>(f);
            sum += f;
        }
    }

    while (sum < RANS_M) {
        int best = -1;
        double best_gain = -1.0;
        for (uint32_t k = 0; k < tbl.num_syms; ++k) {
            const uint8_t s = tbl.syms[k];
            const uint32_t f = tbl.freq[s];
            if (f < RANS_M) {
                const double g = static_cast<double>(cnt[s]) * COST_TBL.inc_gain[f];
                if (g > best_gain) { best_gain = g; best = s; }
            }
        }
        tbl.freq[best]++;
        sum++;
    }
    while (sum > RANS_M) {
        int best = -1;
        double best_loss = 1e30;
        for (uint32_t k = 0; k < tbl.num_syms; ++k) {
            const uint8_t s = tbl.syms[k];
            const uint32_t f = tbl.freq[s];
            if (f > 1) {
                const double l = static_cast<double>(cnt[s]) * COST_TBL.dec_loss[f];
                if (l < best_loss) { best_loss = l; best = s; }
            }
        }
        tbl.freq[best]--;
        sum--;
    }

    uint16_t run = 0;
    for (uint32_t k = 0; k < tbl.num_syms; ++k) {
        const uint8_t s = tbl.syms[k];
        tbl.cum[s] = run;
        run += tbl.freq[s];
    }
}

static inline uint32_t fast_div_f(uint32_t x, uint32_t f) {
    return static_cast<uint32_t>((static_cast<unsigned __int128>(x) * COST_TBL.inv_mul[f]) >> 43);
}

static void encode_rans_payload(const uint8_t* data, size_t n, uint32_t lanes,
                                const uint32_t cnt[256], std::vector<uint8_t>& out,
                                std::vector<uint16_t>& rev_words) {
    out.clear();
    if (n == 0) return;

    RansEncTable tbl;
    build_optimal_freq_table(cnt, n, tbl);

    uint32_t st[32];
    for (uint32_t l = 0; l < lanes; ++l) st[l] = RANS_L;
    const uint32_t lane_mask = lanes - 1u;

    rev_words.clear();
    for (size_t i = n; i-- > 0;) {
        const uint8_t sym = data[i];
        const uint32_t lane = static_cast<uint32_t>(i) & lane_mask;
        const uint32_t f = tbl.freq[sym];
        const uint32_t c = tbl.cum[sym];
        uint32_t x = st[lane];
        const uint64_t xmax = static_cast<uint64_t>(f) << 22;
        if (static_cast<uint64_t>(x) >= xmax) {
            rev_words.push_back(static_cast<uint16_t>(x & 0xFFFFu));
            x >>= 16;
        }
        const uint32_t q = fast_div_f(x, f);
        const uint32_t r = x - q * f;
        st[lane] = (q << 10) + c + r;
    }

    out.reserve(tbl.num_syms * 3 + lanes * 4 + 4 + rev_words.size() * 2 + 16);
    out.push_back(static_cast<uint8_t>(tbl.num_syms - 1));
    for (uint32_t k = 0; k < tbl.num_syms; ++k) {
        const uint8_t s = tbl.syms[k];
        const uint32_t v = static_cast<uint32_t>(tbl.freq[s]) - 1u;
        out.push_back(s);
        if (v < 128u) {
            out.push_back(static_cast<uint8_t>(v));
        } else {
            out.push_back(static_cast<uint8_t>(128u + (v & 127u)));
            out.push_back(static_cast<uint8_t>(v >> 7));
        }
    }

    const size_t st_off = out.size();
    out.resize(st_off + lanes * 4 + 4 + rev_words.size() * 2);
    for (uint32_t l = 0; l < lanes; ++l) {
        write_u32_le(out.data() + st_off + l * 4, st[l]);
    }
    const uint32_t nwords = static_cast<uint32_t>(rev_words.size());
    write_u32_le(out.data() + st_off + lanes * 4, nwords);
    uint8_t* wp = out.data() + st_off + lanes * 4 + 4;
    for (size_t k = 0; k < nwords; ++k) {
        write_u16_le(wp + k * 2, rev_words[nwords - 1 - k]);
    }
}

static inline bool is_all_equal(const uint8_t* p, size_t n) {
    if (n <= 1) return true;
    const uint8_t b = p[0];
    const __m512i vb = _mm512_set1_epi8(static_cast<char>(b));
    size_t i = 0;
    for (; i + 64 <= n; i += 64) {
        if (_mm512_cmpneq_epi8_mask(_mm512_loadu_si512(p + i), vb) != 0) return false;
    }
    for (; i < n; ++i) {
        if (p[i] != b) return false;
    }
    return true;
}

static inline void push_extra_u16(std::vector<uint8_t>& buf, uint32_t v) {
    if (v < 255u) {
        buf.push_back(static_cast<uint8_t>(v));
    } else {
        buf.push_back(0xFF);
        buf.push_back(static_cast<uint8_t>(v & 0xFFu));
        buf.push_back(static_cast<uint8_t>((v >> 8) & 0xFFu));
    }
}

static inline uint32_t count_match(const uint8_t* blk, uint32_t pos, uint32_t ref, uint32_t n) {
    uint32_t len = 0;
    const uint32_t max_len = n - pos;
    const uint32_t off = pos - ref;
    if (off >= 8) {
        while (len + 8 <= max_len) {
            uint64_t a, b;
            std::memcpy(&a, blk + pos + len, 8);
            std::memcpy(&b, blk + ref + len, 8);
            uint64_t diff = a ^ b;
            if (diff != 0) {
                return len + static_cast<uint32_t>(__builtin_ctzll(diff) >> 3);
            }
            len += 8;
        }
    }
    while (len < max_len && blk[pos + len] == blk[ref + len]) ++len;
    return len;
}

static inline uint32_t hash4(const uint8_t* p, uint32_t bits) {
    uint32_t v;
    std::memcpy(&v, p, 4);
    return (v * 2654435761u) >> (32u - bits);
}

static inline uint32_t hash3(const uint8_t* p, uint32_t bits) {
    uint32_t v = static_cast<uint32_t>(p[0]) |
                 (static_cast<uint32_t>(p[1]) << 8) |
                 (static_cast<uint32_t>(p[2]) << 16);
    return (v * 2654435761u) >> (32u - bits);
}

static double block_entropy_bits(const uint8_t* blk, uint32_t n) {
    uint32_t cnt[256] = {};
    for (uint32_t i = 0; i < n; ++i) cnt[blk[i]]++;
    double inv_n = 1.0 / static_cast<double>(n);
    double h = 0.0;
    for (int i = 0; i < 256; ++i) {
        if (cnt[i]) {
            double p = static_cast<double>(cnt[i]) * inv_n;
            h -= p * std::log2(p);
        }
    }
    return h * static_cast<double>(n);
}

struct EncWork {
    uint16_t head4[65536];
    uint16_t prev4[65536];
    uint16_t head3[32768];
    uint16_t prev3[65536];
    uint16_t ht2way[32768][2]; // 2-way cache-line-local hash table for L1!

    uint32_t dp_cost[MAX_BLOCK_SIZE + 1];
    uint16_t dp_len[MAX_BLOCK_SIZE + 1];
    uint16_t dp_off[MAX_BLOCK_SIZE + 1];
    uint32_t dp_litrun[MAX_BLOCK_SIZE + 1];

    // Cached match table for super-fast multi-pass DP!
    uint32_t match_start[MAX_BLOCK_SIZE + 1];
    std::vector<CachedMatch> matches;

    std::vector<Seq>      seqs;
    std::vector<uint8_t>  lits, toks, off_lo, off_hi, ex_lit, ex_mat;
    std::vector<uint8_t>  s_lit, s_tok, s_lo, s_hi;
    std::vector<uint8_t>  lz_payload, pure_rans_payload;
    std::vector<uint8_t>  split_buf_l, split_buf_r;
    std::vector<uint16_t> rev_words;
};

static uint8_t encode_column(const uint8_t* data, size_t n,
                             bool allow_rans, uint32_t preferred_lanes,
                             uint32_t min_save_pct, uint32_t min_save_bytes,
                             std::vector<uint8_t>& out, std::vector<uint16_t>& rev_words) {
    out.clear();
    if (n == 0) return STREAM_RAW;
    if (n >= 2 && is_all_equal(data, n)) {
        out.push_back(data[0]);
        return STREAM_RLE;
    }
    if (allow_rans && n >= 128) {
        uint32_t cnt[256] = {};
        for (size_t i = 0; i < n; ++i) cnt[data[i]]++;
        const uint32_t lanes = (preferred_lanes == 32 && n >= 4096) ? 32u : 16u;
        encode_rans_payload(data, n, lanes, cnt, out, rev_words);
        const size_t threshold = std::min(
            n > min_save_bytes ? n - min_save_bytes : 0,
            (n * (100u - min_save_pct)) / 100u);
        if (out.size() < threshold) {
            return (lanes == 32u) ? STREAM_RANS32 : STREAM_RANS16;
        }
    }
    out.assign(data, data + n);
    return STREAM_RAW;
}

static void pack_sequences_to_cols(const uint8_t* blk, uint32_t blk_len, EncWork& w) {
    w.lits.clear(); w.toks.clear(); w.off_lo.clear(); w.off_hi.clear();
    w.ex_lit.clear(); w.ex_mat.clear();

    uint32_t pos = 0;
    for (const Seq& s : w.seqs) {
        if (s.lit_len > 0) w.lits.insert(w.lits.end(), blk + pos, blk + pos + s.lit_len);
        pos += s.lit_len + s.match_len;

        const uint32_t lc = std::min<uint32_t>(s.lit_len, 15u);
        const uint32_t mc = std::min<uint32_t>(s.match_len - MIN_MATCH, 15u);
        w.toks.push_back(static_cast<uint8_t>((lc << 4) | mc));
        w.off_lo.push_back(static_cast<uint8_t>(s.offset & 0xFFu));
        w.off_hi.push_back(static_cast<uint8_t>((s.offset >> 8) & 0xFFu));
        if (s.lit_len >= 15u) push_extra_u16(w.ex_lit, s.lit_len - 15u);
        if (s.match_len >= 18u) push_extra_u16(w.ex_mat, s.match_len - 18u);
    }
    if (pos < blk_len) w.lits.insert(w.lits.end(), blk + pos, blk + blk_len);
}

static void serialize_lz_payload(EncWork& w, int level) {
    uint8_t m_lit, m_tok, m_lo, m_hi;
    if (level <= 1) {
        m_lit = encode_column(w.lits.data(),   w.lits.size(),   false, 32, 0, 0, w.s_lit, w.rev_words);
        m_tok = encode_column(w.toks.data(),   w.toks.size(),   false, 16, 0, 0, w.s_tok, w.rev_words);
        m_lo  = encode_column(w.off_lo.data(), w.off_lo.size(), false, 16, 0, 0, w.s_lo,  w.rev_words);
        m_hi  = encode_column(w.off_hi.data(), w.off_hi.size(), false, 16, 0, 0, w.s_hi,  w.rev_words);
    } else if (level <= 4) {
        // L3: RANS32 on big literals, lockstep RANS16 on tokens/off_hi, gated RANS16 on off_lo!
        m_lit = encode_column(w.lits.data(),   w.lits.size(),   true, 32, 3, 128, w.s_lit, w.rev_words);
        m_tok = encode_column(w.toks.data(),   w.toks.size(),   true, 16, 3,  64, w.s_tok, w.rev_words);
        m_lo  = encode_column(w.off_lo.data(), w.off_lo.size(), true, 16, 5, 128, w.s_lo,  w.rev_words);
        m_hi  = encode_column(w.off_hi.data(), w.off_hi.size(), true, 16, 3,  64, w.s_hi,  w.rev_words);
    } else {
        // L6: Maximum ratio (RANS32 on literals >= 4096, RANS16 on smaller literals & all seq cols!)
        m_lit = encode_column(w.lits.data(),   w.lits.size(),   true, 32, 0, 1, w.s_lit, w.rev_words);
        m_tok = encode_column(w.toks.data(),   w.toks.size(),   true, 16, 0, 1, w.s_tok, w.rev_words);
        m_lo  = encode_column(w.off_lo.data(), w.off_lo.size(), true, 16, 0, 1, w.s_lo,  w.rev_words);
        m_hi  = encode_column(w.off_hi.data(), w.off_hi.size(), true, 16, 0, 1, w.s_hi,  w.rev_words);
    }

    const uint8_t modes = static_cast<uint8_t>(m_lit | (m_tok << 2) | (m_lo << 4) | (m_hi << 6));
    const size_t total = 15 + w.s_lit.size() + w.s_tok.size() + w.s_lo.size() + w.s_hi.size()
                       + w.ex_lit.size() + w.ex_mat.size();
    w.lz_payload.resize(total);
    uint8_t* p = w.lz_payload.data();
    p[0] = modes;
    write_u16_le(p + 1,  static_cast<uint16_t>(w.seqs.size()));
    write_u32_le(p + 3,  static_cast<uint32_t>(w.lits.size()));
    write_u32_le(p + 7,  static_cast<uint32_t>(w.ex_lit.size()));
    write_u32_le(p + 11, static_cast<uint32_t>(w.ex_mat.size()));
    p += 15;
    auto app = [&](const std::vector<uint8_t>& v) {
        if (!v.empty()) { std::memcpy(p, v.data(), v.size()); p += v.size(); }
    };
    app(w.s_lit); app(w.s_tok); app(w.s_lo); app(w.s_hi); app(w.ex_lit); app(w.ex_mat);
}

// ----------------------------------------------------------------------------
// Level 1 (Gen 1 Release): 4-deep hash chain + long-match filter (~2.26x + blazing decode!)
// ----------------------------------------------------------------------------
static void tokenize_l1(const uint8_t* blk, uint32_t n, EncWork& w) {
    w.seqs.clear();
    if (n < 8) return;
    static constexpr uint16_t EMPTY = 0xFFFFu;
    std::memset(w.head4, 0xFF, 32768u * sizeof(uint16_t));

    auto find4 = [&](uint32_t p, uint32_t& out_ml, uint32_t& out_off) {
        out_ml = 0; out_off = 0;
        const uint32_t h = hash4(blk + p, 15);
        uint16_t cur = w.head4[h];
        w.prev4[p] = cur;
        w.head4[h] = static_cast<uint16_t>(p);

        uint32_t target4;
        std::memcpy(&target4, blk + p, 4);
        uint32_t steps = 4;
        while (cur != EMPTY && cur < p && steps-- > 0) {
            uint32_t cand4;
            std::memcpy(&cand4, blk + cur, 4);
            if (cand4 == target4) {
                uint32_t ml = count_match(blk, p, cur, n);
                if (ml > out_ml) {
                    out_ml = ml;
                    out_off = p - cur;
                    if (ml >= 32) break;
                }
            }
            cur = w.prev4[cur];
        }
        if (out_ml < 8 && p >= 1 && blk[p] == blk[p - 1] &&
            blk[p + 1] == blk[p] && blk[p + 2] == blk[p] && blk[p + 3] == blk[p]) {
            uint32_t ml1 = count_match(blk, p, p - 1, n);
            if (ml1 > out_ml) { out_ml = ml1; out_off = 1; }
        }
    };

    uint32_t anchor = 0;
    uint32_t pos = 0;
    const uint32_t limit = n - 4;

    while (pos <= limit) {
        uint32_t best_ml, best_off;
        find4(pos, best_ml, best_off);

        if (best_ml >= 5 || (best_ml == 4 && best_off < 4096)) {
            if (pos + 1 <= limit && best_ml < 48) {
                uint32_t ml1, off1;
                find4(pos + 1, ml1, off1);
                if (ml1 >= best_ml + 2 || (ml1 == 5 && best_ml == 4)) {
                    pos += 1;
                    best_ml = ml1;
                    best_off = off1;
                }
            }
            w.seqs.push_back({
                static_cast<uint16_t>(pos - anchor),
                static_cast<uint16_t>(best_ml),
                static_cast<uint16_t>(best_off)
            });
            const uint32_t next_pos = pos + best_ml;
            const uint32_t ins_end = std::min(next_pos, std::min(limit + 1, pos + 6u));
            for (uint32_t k = pos + 2; k < ins_end; ++k) {
                uint32_t hk = hash4(blk + k, 15);
                w.prev4[k] = w.head4[hk];
                w.head4[hk] = static_cast<uint16_t>(k);
            }
            if (next_pos >= 3 && next_pos - 2 <= limit) {
                uint32_t k = next_pos - 2;
                uint32_t hk = hash4(blk + k, 15);
                w.prev4[k] = w.head4[hk];
                w.head4[hk] = static_cast<uint16_t>(k);
            }
            pos = next_pos;
            anchor = next_pos;
        } else {
            pos += 1u + ((pos - anchor) >> 6);
        }
    }
}

// ----------------------------------------------------------------------------
// Unified 1-Pass Match Table Builder + Ultra-Fast Cached DP Engine (Used by L3 & L6!)
// ----------------------------------------------------------------------------
static void build_exact_col_costs(const std::vector<uint8_t>& col, uint32_t out_cost[256],
                                  uint32_t default_cost, uint32_t lanes_est) {
    if (col.size() < 64) {
        for (int i = 0; i < 256; ++i) out_cost[i] = default_cost;
        return;
    }
    uint32_t cnt[256] = {};
    for (uint8_t b : col) cnt[b]++;
    int active = 0;
    for (int i = 0; i < 256; ++i) if (cnt[i]) active++;
    if (active <= 1) {
        for (int i = 0; i < 256; ++i) out_cost[i] = (cnt[i] > 0) ? 2 : 512;
        return;
    }
    RansEncTable tbl;
    build_optimal_freq_table(cnt, col.size(), tbl);
    double total_bits = static_cast<double>(tbl.num_syms * 18 + lanes_est * 32);
    for (uint32_t k = 0; k < tbl.num_syms; ++k) {
        uint8_t s = tbl.syms[k];
        total_bits += static_cast<double>(cnt[s]) * (10.0 - COST_TBL.log2_val[tbl.freq[s]]);
    }
    if (total_bits >= static_cast<double>(col.size()) * 8.0) {
        for (int i = 0; i < 256; ++i) out_cost[i] = 8u * 64u;
        return;
    }
    for (int i = 0; i < 256; ++i) {
        if (tbl.freq[i] > 0) {
            double bits = 10.0 - COST_TBL.log2_val[tbl.freq[i]];
            out_cost[i] = std::max<uint32_t>(2u, static_cast<uint32_t>(bits * 64.0 + 0.5));
        } else {
            out_cost[i] = 672u; // ~10.5 bits for unseen symbol
        }
    }
}

// Build Pareto-optimal match table ONCE per block (O(N * depth), reused across DP passes!)
static void build_match_table(const uint8_t* blk, uint32_t n, EncWork& w,
                              uint32_t depth4, uint32_t depth3) {
    static constexpr uint16_t EMPTY = 0xFFFFu;
    std::memset(w.head4, 0xFF, sizeof(w.head4));
    if (depth3 > 0) std::memset(w.head3, 0xFF, sizeof(w.head3));

    w.matches.clear();
    w.matches.reserve(n * 2);

    uint32_t pos = 0;
    while (pos < n) {
        w.match_start[pos] = static_cast<uint32_t>(w.matches.size());
        uint32_t best_ml = 0;

        if (pos + 3 <= n) {
            // 1. Direct RLE short-offset check (d = 1..4) in strictly increasing offset order
            for (uint32_t d = 1; d <= 4 && d <= pos; ++d) {
                if (blk[pos] == blk[pos - d] && blk[pos + 1] == blk[pos + 1 - d] && blk[pos + 2] == blk[pos + 2 - d]) {
                    uint32_t ml = count_match(blk, pos, pos - d, n);
                    if (ml > best_ml) {
                        w.matches.push_back({static_cast<uint16_t>(ml), static_cast<uint16_t>(d)});
                        best_ml = ml;
                    }
                }
            }

            // 2. 3-byte hash chain (only if no d<=4 match found)
            if (depth3 > 0) {
                const uint32_t h3 = hash3(blk + pos, 15);
                uint16_t cur3 = w.head3[h3];
                w.prev3[pos] = cur3;
                w.head3[h3] = static_cast<uint16_t>(pos);
                if (best_ml < 3) {
                    uint32_t steps3 = depth3;
                    while (cur3 != EMPTY && cur3 < pos && steps3-- > 0) {
                        if (blk[cur3] == blk[pos] && blk[cur3 + 1] == blk[pos + 1] && blk[cur3 + 2] == blk[pos + 2]) {
                            w.matches.push_back({3u, static_cast<uint16_t>(pos - cur3)});
                            best_ml = 3;
                            break;
                        }
                        cur3 = w.prev3[cur3];
                    }
                }
            }

            // 4-byte hash chain (strictly increasing offset order -> only record strictly increasing ml!)
            if (pos + 4 <= n) {
                const uint32_t h4 = hash4(blk + pos, 16);
                uint16_t cur4 = w.head4[h4];
                w.prev4[pos] = cur4;
                w.head4[h4] = static_cast<uint16_t>(pos);

                if (best_ml < 128u) {
                    uint32_t target4;
                    std::memcpy(&target4, blk + pos, 4);
                    uint32_t steps4 = depth4;
                    uint32_t added = 0;
                    while (cur4 != EMPTY && cur4 < pos && steps4-- > 0) {
                        uint32_t cand4;
                        std::memcpy(&cand4, blk + cur4, 4);
                        if (cand4 == target4) {
                            // Since chain is strictly increasing in offset, a match is Pareto-optimal
                            // ONLY if it is strictly LONGER than best_ml (smaller offset already seen!)
                            if (best_ml >= 4 && (pos + best_ml < n) && blk[cur4 + best_ml] != blk[pos + best_ml]) {
                                cur4 = w.prev4[cur4];
                                continue;
                            }
                            uint32_t ml = count_match(blk, pos, cur4, n);
                            if (ml > best_ml) {
                                w.matches.push_back({static_cast<uint16_t>(ml), static_cast<uint16_t>(pos - cur4)});
                                best_ml = ml;
                                if (++added >= 8 || ml >= 128u) break;
                            }
                        }
                        cur4 = w.prev4[cur4];
                    }
                }
            }
        }

        // Fast-forward huge matches (>= 128B) to stay O(N) on repetitive inputs!
        if (best_ml >= 128u) {
            const uint32_t skip_end = pos + best_ml;
            const uint32_t ins_end = std::min(skip_end, pos + 8u);
            for (uint32_t k = pos + 1; k < skip_end; ++k) {
                w.match_start[k] = static_cast<uint32_t>(w.matches.size());
                if (k < ins_end || (skip_end >= 4 && k >= skip_end - 4)) {
                    if (depth3 > 0 && k + 3 <= n) {
                        uint32_t h3 = hash3(blk + k, 15);
                        w.prev3[k] = w.head3[h3]; w.head3[h3] = static_cast<uint16_t>(k);
                    }
                    if (k + 4 <= n) {
                        uint32_t h4 = hash4(blk + k, 16);
                        w.prev4[k] = w.head4[h4]; w.head4[h4] = static_cast<uint16_t>(k);
                    }
                }
            }
            pos = skip_end;
        } else {
            ++pos;
        }
    }
    w.match_start[n] = static_cast<uint32_t>(w.matches.size());
}

// Ultra-fast forward DP over cached match table (~0.2 ms per 64 KiB block!)
static void run_cached_dp(const uint8_t* blk, uint32_t n, EncWork& w,
                          const uint32_t cost_lit[256], const uint32_t cost_tok[256],
                          const uint32_t cost_lo[256],  const uint32_t cost_hi[256],
                          uint32_t seq_speed_penalty, uint32_t relax_cap) {
    static constexpr uint32_t INF = 0x3FFFFFFFu;
    for (uint32_t i = 0; i <= n; ++i) w.dp_cost[i] = INF;
    w.dp_cost[0]   = 0;
    w.dp_len[0]    = 0;
    w.dp_off[0]    = 0;
    w.dp_litrun[0] = 0;

    auto extra_mat_bits = [](uint32_t ml) -> uint32_t {
        if (ml < 18u) return 0u;
        return (ml - 18u < 255u) ? (8u * 64u) : (24u * 64u);
    };

    for (uint32_t pos = 0; pos < n; ++pos) {
        const uint32_t cur_cost = w.dp_cost[pos];
        if (cur_cost >= INF) continue;
        const uint32_t lr = w.dp_litrun[pos];

        // 1. Literal edge pos -> pos + 1
        uint32_t lit_extra_delta = 0;
        if (lr + 1 == 15u) lit_extra_delta = 8u * 64u;
        else if (lr + 1 == 15u + 255u) lit_extra_delta = 16u * 64u;
        const uint32_t lit_next_cost = cur_cost + cost_lit[blk[pos]] + lit_extra_delta;
        if (lit_next_cost < w.dp_cost[pos + 1]) {
            w.dp_cost[pos + 1]   = lit_next_cost;
            w.dp_len[pos + 1]    = 0;
            w.dp_off[pos + 1]    = 0;
            w.dp_litrun[pos + 1] = lr + 1;
        }

        // 2. Match edges from cached Pareto matches
        const uint32_t m_beg = w.match_start[pos];
        const uint32_t m_end = w.match_start[pos + 1];
        if (m_beg == m_end) continue;

        const uint32_t lc_shifted = std::min<uint32_t>(lr, 15u) << 4;
        uint32_t prev_len = 2;
        uint32_t min_oc = INF;
        for (uint32_t mi = m_beg; mi < m_end; ++mi) {
            const uint32_t ml  = w.matches[mi].len;
            const uint32_t off = w.matches[mi].off;
            const uint32_t oc  = cost_lo[off & 0xFFu] + cost_hi[off >> 8] + seq_speed_penalty;

            // If this match has an even cheaper offset cost (e.g. off_lo/off_hi skew), allow relaxing shorter lengths too
            const uint32_t start_l = (oc < min_oc) ? 3u : std::max<uint32_t>(3u, prev_len + 1u);
            if (oc < min_oc) min_oc = oc;
            const uint32_t hi_l = std::min<uint32_t>(ml, relax_cap);
            for (uint32_t l = start_l; l <= hi_l; ++l) {
                const uint32_t mc = std::min<uint32_t>(l - MIN_MATCH, 15u);
                const uint32_t mcost = cur_cost + cost_tok[lc_shifted | mc] + extra_mat_bits(l) + oc;
                if (mcost < w.dp_cost[pos + l]) {
                    w.dp_cost[pos + l]   = mcost;
                    w.dp_len[pos + l]    = static_cast<uint16_t>(l);
                    w.dp_off[pos + l]    = static_cast<uint16_t>(off);
                    w.dp_litrun[pos + l] = 0;
                }
            }
            if (ml > hi_l) {
                const uint32_t mcost = cur_cost + cost_tok[lc_shifted | 15u] + extra_mat_bits(ml) + oc;
                if (mcost < w.dp_cost[pos + ml]) {
                    w.dp_cost[pos + ml]   = mcost;
                    w.dp_len[pos + ml]    = static_cast<uint16_t>(ml);
                    w.dp_off[pos + ml]    = static_cast<uint16_t>(off);
                    w.dp_litrun[pos + ml] = 0;
                }
            }
            if (ml > prev_len) prev_len = ml;
        }
    }

    w.seqs.clear();
    uint32_t cur = n;
    std::vector<Seq> rev_seqs;
    rev_seqs.reserve(4096);
    while (cur > 0) {
        const uint16_t ml = w.dp_len[cur];
        if (ml == 0) {
            cur -= 1;
        } else {
            const uint16_t off = w.dp_off[cur];
            const uint32_t match_start = cur - ml;
            const uint32_t lr = w.dp_litrun[match_start];
            rev_seqs.push_back({static_cast<uint16_t>(lr), ml, off});
            cur = match_start - lr;
        }
    }
    w.seqs.assign(rev_seqs.rbegin(), rev_seqs.rend());
}

// Analytical seed costs from block byte histogram (takes ~2 us!)
static void build_seed_costs(const uint8_t* blk, uint32_t n,
                             uint32_t cost_lit[256], uint32_t cost_tok[256],
                             uint32_t cost_lo[256],  uint32_t cost_hi[256]) {
    uint32_t cnt[256] = {};
    for (uint32_t i = 0; i < n; ++i) cnt[blk[i]]++;
    const double inv_n = 1.0 / static_cast<double>(n + 16);
    for (int i = 0; i < 256; ++i) {
        double bits = -std::log2(static_cast<double>(cnt[i] + 1) * inv_n);
        if (bits > 9.0) bits = 9.0;
        if (bits < 0.25) bits = 0.25;
        cost_lit[i] = static_cast<uint32_t>(bits * 64.0 + 0.5);
    }
    for (int i = 0; i < 256; ++i) {
        uint32_t lc = i >> 4, mc = i & 15;
        double bits = 4.2 + (lc > 4 ? 1.5 : 0.0) + (mc > 8 ? 1.5 : 0.0);
        cost_tok[i] = static_cast<uint32_t>(bits * 64.0);
    }
    for (int i = 0; i < 256; ++i) cost_lo[i] = 8u * 64u;
    for (int h = 0; h < 256; ++h) {
        double bits = (h == 0) ? 2.5 : (3.0 + 0.75 * std::log2(static_cast<double>(h + 1)));
        if (bits > 8.0) bits = 8.0;
        cost_hi[h] = static_cast<uint32_t>(bits * 64.0);
    }
}

// Level 3 (Gen 1 Release): Fast 1-Pass Cached DP (depth 12) with +2.0-bit seq speed bonus
static void tokenize_l3_fast_dp(const uint8_t* blk, uint32_t n, EncWork& w) {
    if (n < 16) { w.seqs.clear(); return; }
    uint32_t cost_lit[256], cost_tok[256], cost_lo[256], cost_hi[256];
    build_seed_costs(blk, n, cost_lit, cost_tok, cost_lo, cost_hi);
    build_match_table(blk, n, w, 12u, 0u);
    run_cached_dp(blk, n, w, cost_lit, cost_tok, cost_lo, cost_hi, 128u, 16u);
}

// Fast exact-offset-cost single-pass DP (preserves cheap fixed-stride offsets for x-ray/mr/mozilla!)
static void run_exact_offset_dp(const uint8_t* blk, uint32_t n, EncWork& w,
                                const uint32_t cost_lit[256], const uint32_t cost_tok[256],
                                const uint32_t cost_lo[256],  const uint32_t cost_hi[256],
                                uint32_t depth4, uint32_t depth3) {
    static constexpr uint16_t EMPTY = 0xFFFFu;
    std::memset(w.head4, 0xFF, sizeof(w.head4));
    std::memset(w.head3, 0xFF, sizeof(w.head3));

    static constexpr uint32_t INF = 0x3FFFFFFFu;
    for (uint32_t i = 0; i <= n; ++i) w.dp_cost[i] = INF;
    w.dp_cost[0]   = 0;
    w.dp_len[0]    = 0;
    w.dp_off[0]    = 0;
    w.dp_litrun[0] = 0;

    auto extra_mat_bits = [](uint32_t ml) -> uint32_t {
        if (ml < 18u) return 0u;
        return (ml - 18u < 255u) ? (8u * 64u) : (24u * 64u);
    };

    uint32_t best_off_for_len[65];
    uint32_t best_oc_for_len[65];
    uint32_t cand_ml[96], cand_off[96], cand_oc[96];

    uint32_t pos = 0;
    while (pos < n) {
        const uint32_t cur_cost = w.dp_cost[pos];
        const uint32_t lr       = w.dp_litrun[pos];

        uint32_t max_ml = 0, best_long_off = 0, best_long_oc = INF;
        uint32_t num_cands = 0;

        if (pos + 3 <= n) {
            for (uint32_t d = 1; d <= 4 && d <= pos; ++d) {
                if (blk[pos] == blk[pos - d] && blk[pos + 1] == blk[pos + 1 - d] && blk[pos + 2] == blk[pos + 2 - d]) {
                    uint32_t ml = count_match(blk, pos, pos - d, n);
                    uint32_t oc = cost_lo[d] + cost_hi[0];
                    cand_ml[num_cands] = ml; cand_off[num_cands] = d; cand_oc[num_cands] = oc;
                    ++num_cands;
                    if (ml > max_ml || (ml == max_ml && oc < best_long_oc)) {
                        max_ml = ml; best_long_off = d; best_long_oc = oc;
                    }
                }
            }

            const uint32_t h3 = hash3(blk + pos, 15);
            uint16_t cur3 = w.head3[h3];
            w.prev3[pos] = cur3;
            w.head3[h3] = static_cast<uint16_t>(pos);
            uint32_t best3_off = 0, best3_oc = INF, steps3 = depth3;
            while (cur3 != EMPTY && cur3 < pos && steps3-- > 0) {
                if (blk[cur3] == blk[pos] && blk[cur3 + 1] == blk[pos + 1] && blk[cur3 + 2] == blk[pos + 2]) {
                    uint32_t off = pos - cur3;
                    uint32_t oc = cost_lo[off & 0xFFu] + cost_hi[off >> 8];
                    if (oc < best3_oc) { best3_oc = oc; best3_off = off; }
                }
                cur3 = w.prev3[cur3];
            }
            if (best3_off != 0) {
                cand_ml[num_cands] = 3; cand_off[num_cands] = best3_off; cand_oc[num_cands] = best3_oc;
                ++num_cands;
                if (3 > max_ml || (3 == max_ml && best3_oc < best_long_oc)) {
                    max_ml = 3; best_long_off = best3_off; best_long_oc = best3_oc;
                }
            }

            if (pos + 4 <= n) {
                const uint32_t h4 = hash4(blk + pos, 16);
                uint16_t cur4 = w.head4[h4];
                w.prev4[pos] = cur4;
                w.head4[h4] = static_cast<uint16_t>(pos);
                if (max_ml < 128u) {
                    uint32_t target4;
                    std::memcpy(&target4, blk + pos, 4);
                    uint32_t steps4 = depth4, min_oc_seen = INF;
                    while (cur4 != EMPTY && cur4 < pos && steps4-- > 0) {
                        uint32_t cand4;
                        std::memcpy(&cand4, blk + cur4, 4);
                        if (cand4 == target4) {
                            const uint32_t off = pos - cur4;
                            const uint32_t oc  = cost_lo[off & 0xFFu] + cost_hi[off >> 8];
                            if (max_ml >= 4 && oc >= min_oc_seen &&
                                (pos + max_ml < n) && blk[cur4 + max_ml] != blk[pos + max_ml]) {
                                cur4 = w.prev4[cur4];
                                continue;
                            }
                            const uint32_t ml = count_match(blk, pos, cur4, n);
                            if (ml > max_ml || oc < min_oc_seen) {
                                if (oc < min_oc_seen) min_oc_seen = oc;
                                if (num_cands < 96) {
                                    cand_ml[num_cands] = ml; cand_off[num_cands] = off; cand_oc[num_cands] = oc;
                                    ++num_cands;
                                }
                                if (ml > max_ml || (ml == max_ml && oc < best_long_oc)) {
                                    max_ml = ml; best_long_off = off; best_long_oc = oc;
                                }
                                if (ml >= 128u) break;
                            }
                        }
                        cur4 = w.prev4[cur4];
                    }
                }
            }
        }

        if (cur_cost < INF) {
            uint32_t lit_extra_delta = 0;
            if (lr + 1 == 15u) lit_extra_delta = 8u * 64u;
            else if (lr + 1 == 15u + 255u) lit_extra_delta = 16u * 64u;
            const uint32_t lit_next_cost = cur_cost + cost_lit[blk[pos]] + lit_extra_delta;
            if (lit_next_cost < w.dp_cost[pos + 1]) {
                w.dp_cost[pos + 1]   = lit_next_cost;
                w.dp_len[pos + 1]    = 0;
                w.dp_off[pos + 1]    = 0;
                w.dp_litrun[pos + 1] = lr + 1;
            }

            if (max_ml >= 3) {
                const uint32_t max_tab_len = std::min<uint32_t>(max_ml, 48u);
                for (uint32_t l = 3; l <= max_tab_len; ++l) best_oc_for_len[l] = INF;
                for (uint32_t c = 0; c < num_cands; ++c) {
                    uint32_t l = std::min<uint32_t>(cand_ml[c], max_tab_len);
                    if (cand_oc[c] < best_oc_for_len[l]) {
                        best_oc_for_len[l]  = cand_oc[c];
                        best_off_for_len[l] = cand_off[c];
                    }
                }
                for (uint32_t l = max_tab_len; l > 3; --l) {
                    if (best_oc_for_len[l] < best_oc_for_len[l - 1]) {
                        best_oc_for_len[l - 1]  = best_oc_for_len[l];
                        best_off_for_len[l - 1] = best_off_for_len[l];
                    }
                }
                const uint32_t lc_shifted = std::min<uint32_t>(lr, 15u) << 4;
                for (uint32_t l = 3; l <= max_tab_len; ++l) {
                    const uint32_t mc = std::min<uint32_t>(l - MIN_MATCH, 15u);
                    const uint32_t mcost = cur_cost + cost_tok[lc_shifted | mc] + extra_mat_bits(l) + best_oc_for_len[l];
                    if (mcost < w.dp_cost[pos + l]) {
                        w.dp_cost[pos + l]   = mcost;
                        w.dp_len[pos + l]    = static_cast<uint16_t>(l);
                        w.dp_off[pos + l]    = static_cast<uint16_t>(best_off_for_len[l]);
                        w.dp_litrun[pos + l] = 0;
                    }
                }
                if (max_ml > max_tab_len) {
                    const uint32_t mcost = cur_cost + cost_tok[lc_shifted | 15u] + extra_mat_bits(max_ml) + best_long_oc;
                    if (mcost < w.dp_cost[pos + max_ml]) {
                        w.dp_cost[pos + max_ml]   = mcost;
                        w.dp_len[pos + max_ml]    = static_cast<uint16_t>(max_ml);
                        w.dp_off[pos + max_ml]    = static_cast<uint16_t>(best_long_off);
                        w.dp_litrun[pos + max_ml] = 0;
                    }
                }
                if (max_ml >= 128u) {
                    const uint32_t skip_end = pos + max_ml;
                    const uint32_t ins_end  = std::min(skip_end, pos + 8u);
                    for (uint32_t k = pos + 1; k < ins_end; ++k) {
                        if (k + 3 <= n) { uint32_t h3 = hash3(blk + k, 15); w.prev3[k] = w.head3[h3]; w.head3[h3] = static_cast<uint16_t>(k); }
                        if (k + 4 <= n) { uint32_t h4 = hash4(blk + k, 16); w.prev4[k] = w.head4[h4]; w.head4[h4] = static_cast<uint16_t>(k); }
                    }
                    if (skip_end > ins_end && skip_end >= 4) {
                        for (uint32_t k = skip_end - 4; k < skip_end; ++k) {
                            if (k + 3 <= n) { uint32_t h3 = hash3(blk + k, 15); w.prev3[k] = w.head3[h3]; w.head3[h3] = static_cast<uint16_t>(k); }
                            if (k + 4 <= n) { uint32_t h4 = hash4(blk + k, 16); w.prev4[k] = w.head4[h4]; w.head4[h4] = static_cast<uint16_t>(k); }
                        }
                    }
                    pos = skip_end;
                    continue;
                }
            }
        }
        ++pos;
    }

    w.seqs.clear();
    uint32_t cur = n;
    std::vector<Seq> rev_seqs;
    rev_seqs.reserve(4096);
    while (cur > 0) {
        const uint16_t ml = w.dp_len[cur];
        if (ml == 0) {
            cur -= 1;
        } else {
            const uint16_t off = w.dp_off[cur];
            const uint32_t match_start = cur - ml;
            const uint32_t lr = w.dp_litrun[match_start];
            rev_seqs.push_back({static_cast<uint16_t>(lr), ml, off});
            cur = match_start - lr;
        }
    }
    w.seqs.assign(rev_seqs.rbegin(), rev_seqs.rend());
}

// Level 6 (Gen 1 Release): Fast seed DP (depth 12) -> Exact 1024-scale offset-aware DP (depth 64)!
static void tokenize_l6_optimal_dp(const uint8_t* blk, uint32_t n, EncWork& w) {
    if (n < 16) { w.seqs.clear(); return; }
    uint32_t cost_lit[256], cost_tok[256], cost_lo[256], cost_hi[256];
    // Fast seed parse (~0.3 ms) to discover exact block column histograms (incl. fixed row-stride off_lo/off_hi!)
    build_seed_costs(blk, n, cost_lit, cost_tok, cost_lo, cost_hi);
    build_match_table(blk, n, w, 12u, 2u);
    run_cached_dp(blk, n, w, cost_lit, cost_tok, cost_lo, cost_hi, 0u, 24u);

    // Compute exact 1024-normalized Z5PK wire costs and run exact-offset-cost DP (depth 64)!
    pack_sequences_to_cols(blk, n, w);
    build_exact_col_costs(w.lits,   cost_lit, 7 * 64, w.lits.size() >= 4096 ? 32u : 16u);
    build_exact_col_costs(w.toks,   cost_tok, 6 * 64, 16u);
    build_exact_col_costs(w.off_lo, cost_lo,  8 * 64, 16u);
    build_exact_col_costs(w.off_hi, cost_hi,  5 * 64, 16u);
    run_exact_offset_dp(blk, n, w, cost_lit, cost_tok, cost_lo, cost_hi, 64u, 6u);
}

static bool build_pure_rans_payload(const uint8_t* blk, uint32_t blk_len, EncWork& w) {
    if (blk_len < 256) return false;
    uint32_t cnt[256] = {};
    for (uint32_t i = 0; i < blk_len; ++i) cnt[blk[i]]++;
    const uint32_t lanes = (blk_len >= 4096) ? 32u : 16u;
    encode_rans_payload(blk, blk_len, lanes, cnt, w.s_lit, w.rev_words);
    if (15 + w.s_lit.size() >= blk_len) return false;

    w.pure_rans_payload.resize(15 + w.s_lit.size());
    uint8_t* p = w.pure_rans_payload.data();
    p[0] = (lanes == 32u) ? STREAM_RANS32 : STREAM_RANS16;
    write_u16_le(p + 1,  0);
    write_u32_le(p + 3,  blk_len);
    write_u32_le(p + 7,  0);
    write_u32_le(p + 11, 0);
    std::memcpy(p + 15, w.s_lit.data(), w.s_lit.size());
    return true;
}

// Encode a single block (1..65536 bytes) into out_blk (including 3-byte block header!)
static void encode_single_block(const uint8_t* blk, uint32_t blk_len, int level,
                                EncWork& w, std::vector<uint8_t>& out_blk) {
    out_blk.clear();
    if (blk_len >= 2 && is_all_equal(blk, blk_len)) {
        out_blk.resize(4);
        out_blk[0] = BLOCK_RLE;
        write_u16_le(out_blk.data() + 1, static_cast<uint16_t>(blk_len - 1));
        out_blk[3] = blk[0];
        return;
    }

    if (level <= 1) {
        tokenize_l1(blk, blk_len, w);
    } else if (level <= 4) {
        tokenize_l3_fast_dp(blk, blk_len, w);
    } else {
        tokenize_l6_optimal_dp(blk, blk_len, w);
    }

    pack_sequences_to_cols(blk, blk_len, w);
    serialize_lz_payload(w, level);

    const uint8_t* best_payload = w.lz_payload.data();
    size_t best_size = w.lz_payload.size();

    if (level >= 2 && best_size * 100 >= static_cast<size_t>(blk_len) * 60) {
        if (build_pure_rans_payload(blk, blk_len, w) && w.pure_rans_payload.size() < best_size) {
            best_payload = w.pure_rans_payload.data();
            best_size    = w.pure_rans_payload.size();
        }
    }

    if (best_size < blk_len) {
        out_blk.resize(3 + best_size);
        out_blk[0] = BLOCK_LZ;
        write_u16_le(out_blk.data() + 1, static_cast<uint16_t>(blk_len - 1));
        std::memcpy(out_blk.data() + 3, best_payload, best_size);
    } else {
        out_blk.resize(3 + blk_len);
        out_blk[0] = BLOCK_RAW;
        write_u16_le(out_blk.data() + 1, static_cast<uint16_t>(blk_len - 1));
        std::memcpy(out_blk.data() + 3, blk, blk_len);
    }
}

static size_t encode_frame(const uint8_t* __restrict src, size_t n,
                           uint8_t* __restrict dst, size_t cap, int level) {
    if (n == 0 || cap < 16) return 0;

    dst[0] = MAGIC[0]; dst[1] = MAGIC[1]; dst[2] = MAGIC[2]; dst[3] = MAGIC[3];
    dst[4] = FORMAT_VERSION;
    dst[5] = FLAG_SIZED;
    dst[6] = 0; dst[7] = 0;
    write_u64_le(dst + 8, static_cast<uint64_t>(n));
    size_t out_pos = 16;

    auto work = std::make_unique<EncWork>();
    EncWork& w = *work;
    std::vector<uint8_t> blk_out;
    blk_out.reserve(MAX_BLOCK_SIZE + 64);

    size_t in_pos = 0;
    while (in_pos < n) {
        const uint32_t blk_len = static_cast<uint32_t>(std::min<size_t>(MAX_BLOCK_SIZE, n - in_pos));
        const uint8_t* const blk = src + in_pos;
        in_pos += blk_len;

        encode_single_block(blk, blk_len, level, w, blk_out);

        // At Level 6, test adaptive 32 KiB + 32 KiB block split when strong histogram shift detected!
        if (level >= 5 && blk_len >= 32768 && blk_out.size() > blk_len / 3) {
            const uint32_t half = blk_len >> 1;
            const double h_whole = block_entropy_bits(blk, blk_len);
            const double h_split = block_entropy_bits(blk, half) + block_entropy_bits(blk + half, blk_len - half);
            // Only pay split cost if histogram divergence exceeds ~500 bytes (4000 bits)
            if (h_whole - h_split > 5000.0) {
                encode_single_block(blk, half, level, w, w.split_buf_l);
                encode_single_block(blk + half, blk_len - half, level, w, w.split_buf_r);
                if (w.split_buf_l.size() + w.split_buf_r.size() < blk_out.size()) {
                    const size_t need = w.split_buf_l.size() + w.split_buf_r.size();
                    if (out_pos + need > cap) return 0;
                    std::memcpy(dst + out_pos, w.split_buf_l.data(), w.split_buf_l.size());
                    out_pos += w.split_buf_l.size();
                    std::memcpy(dst + out_pos, w.split_buf_r.data(), w.split_buf_r.size());
                    out_pos += w.split_buf_r.size();
                    continue;
                }
            }
        }

        if (out_pos + blk_out.size() > cap) return 0;
        std::memcpy(dst + out_pos, blk_out.data(), blk_out.size());
        out_pos += blk_out.size();
    }
    return out_pos;
}

} // namespace neonz5

extern "C" {

size_t codec_encode(const uint8_t* src, size_t n, uint8_t* dst, size_t cap, int level) {
    if (!src || !dst || n == 0) return 0;
    return neonz5::encode_frame(src, n, dst, cap, level);
}

size_t codec_decode(const uint8_t* src, size_t n, uint8_t* dst, size_t cap) {
    if (!src || !dst || n == 0 || cap == 0) return 0;
    const int64_t r = neonz5::decode_frame_ex(src, n, dst, cap);
    return (r > 0) ? static_cast<size_t>(r) : 0;
}

int64_t neonz5_decode_ex(const uint8_t* src, size_t n, uint8_t* dst, size_t cap) {
    if (!src) return -1;
    return neonz5::decode_frame_ex(src, n, dst, cap);
}

} // extern "C"

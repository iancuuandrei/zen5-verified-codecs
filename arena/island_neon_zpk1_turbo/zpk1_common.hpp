#pragma once
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <array>

namespace zpk1 {

static constexpr uint32_t BLOCK_MAX = 262144;
static constexpr uint32_t TAIL_MIN  = 64;
static constexpr uint32_t MIN_MATCH = 4;
static constexpr uint32_t MAX_LIT   = 270;
static constexpr uint32_t MAX_LEN   = 273;
static constexpr uint32_t MAX_DIST  = 65536;
static constexpr uint32_t LANES     = 64;

static constexpr uint8_t MODE_RAW  = 0;
static constexpr uint8_t MODE_LZ   = 1;
static constexpr uint8_t MODE_RANS = 2;

static inline uint16_t rd16(const uint8_t *p) noexcept {
    uint16_t v;
    std::memcpy(&v, p, 2);
    return v;
}

static inline uint32_t rd24(const uint8_t *p) noexcept {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16);
}

static inline uint32_t rd32(const uint8_t *p) noexcept {
    uint32_t v;
    std::memcpy(&v, p, 4);
    return v;
}

static inline uint64_t rd64(const uint8_t *p) noexcept {
    uint64_t v;
    std::memcpy(&v, p, 8);
    return v;
}

static inline void wr16(uint8_t *p, uint16_t v) noexcept {
    std::memcpy(p, &v, 2);
}

static inline void wr24(uint8_t *p, uint32_t v) noexcept {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
}

static inline void wr32(uint8_t *p, uint32_t v) noexcept {
    std::memcpy(p, &v, 4);
}

static inline void wr64(uint8_t *p, uint64_t v) noexcept {
    std::memcpy(p, &v, 8);
}

static inline uint64_t fnv1a64(const uint8_t *data, size_t n) noexcept {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < n; ++i) {
        h ^= data[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

// Pure compile-time constexpr decoder tables (zero runtime guard, zero GOT reload!)
struct alignas(4) TokDec {
    uint8_t lit_base; // 0..15
    uint8_t mat_base; // 0, 4..18
    uint8_t lit_mask; // 0 or 0xFF
    uint8_t mat_mask; // 0 or 0xFF
};

struct DecTables {
    alignas(64) TokDec tok[256];
    alignas(64) uint8_t perm32[32][32];
    alignas(64) uint8_t perm64[64][64];
    alignas(64) uint8_t step64[64];
    alignas(64) uint8_t iota64[64];
    alignas(64) uint32_t rcp24[256]; // ceil(2^24 / f) for f=1..255

    constexpr DecTables() noexcept
        : tok{}, perm32{}, perm64{}, step64{}, iota64{}, rcp24{} {
        for (int t = 0; t < 256; ++t) {
            uint8_t ln = (uint8_t)(t >> 4);
            uint8_t mn = (uint8_t)(t & 15);
            tok[t].lit_base = ln;
            tok[t].mat_base = (mn == 0) ? 0 : (uint8_t)(mn + 3);
            tok[t].lit_mask = (ln == 15) ? 0xFFu : 0u;
            tok[t].mat_mask = (mn == 15) ? 0xFFu : 0u;
        }
        for (int d = 1; d < 32; ++d) {
            for (int i = 0; i < 32; ++i) {
                perm32[d][i] = (uint8_t)(i % d);
            }
        }
        for (int d = 1; d < 64; ++d) {
            for (int i = 0; i < 64; ++i) {
                perm64[d][i] = (uint8_t)(i % d);
            }
            step64[d] = (uint8_t)(64 - (64 % d));
        }
        for (int i = 0; i < 64; ++i) {
            iota64[i] = (uint8_t)i;
        }
        rcp24[0] = 0;
        for (uint32_t f = 1; f < 256; ++f) {
            rcp24[f] = ((1u << 24) + f - 1u) / f;
        }
    }
};

static constexpr DecTables DEC_TBL{};

// Encoder-only math tables
struct EncTables {
    double log2_tbl[257];
    uint32_t cost_q8[257]; // round(-256 * log2(f / 256.0))
};

inline const EncTables &get_enc_tables() noexcept {
    static const EncTables tbl = []() {
        EncTables t{};
        t.log2_tbl[0] = 0.0;
        t.cost_q8[0] = 2048;
        for (int f = 1; f <= 256; ++f) {
            double l2 = std::log2((double)f);
            t.log2_tbl[f] = l2;
            double bits = 8.0 - l2;
            t.cost_q8[f] = (uint32_t)std::llround(bits * 256.0);
        }
        return t;
    }();
    return tbl;
}

} // namespace zpk1

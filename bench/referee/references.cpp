#include "codec.h"
#if defined(MISA)
#include <misa77/misa77.h>
#elif defined(ZSTD)
#include <zstd.h>
#elif defined(LZ4)
#include <lz4.h>
#include <lz4hc.h>
#include <climits>
#else
#error "Choose MISA, ZSTD or LZ4"
#endif

size_t codec_encode(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, int level) {
#if defined(MISA)
    if (!misa77::config::valid_level(level)) return 0;
    return misa77::compress(src,n,dst,cap,misa77::config((int8_t)level));
#elif defined(ZSTD)
    size_t r = ZSTD_compress(dst,cap,src,n,level);
    return ZSTD_isError(r) ? 0 : r;
#else
    if (n>LZ4_MAX_INPUT_SIZE || cap>INT_MAX) return 0;
    if (level==1) return LZ4_compress_default((const char*)src,(char*)dst,n,cap);
    if (level==9) return LZ4_compress_HC((const char*)src,(char*)dst,n,cap,9);
    return 0;
#endif
}

size_t codec_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t cap) {
#if defined(MISA)
    return misa77::decompress(src,n,dst,cap);
#elif defined(ZSTD)
    size_t r = ZSTD_decompress(dst,cap,src,n);
    return ZSTD_isError(r) ? 0 : r;
#else
    if (n>INT_MAX || cap>INT_MAX) return 0;
    int r = LZ4_decompress_safe((const char*)src,(char*)dst,n,cap);
    return r<0 ? 0 : (size_t)r;
#endif
}

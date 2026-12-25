#include "codec.h"
#include "compress_dispatch.h"
#include "decompress_dispatch.h"

// Mirror the public dispatcher's header length and level checks before
// selecting the upstream portable entry points unconditionally.
size_t codec_encode(const uint8_t* src, size_t n, uint8_t* dst, size_t cap, int level) {
    if (!misa77::config::valid_level(level)) return 0;
    return misa77::compress_portable(src,n,dst,cap,misa77::config((int8_t)level));
}
size_t codec_decode(const uint8_t* src, size_t n, uint8_t* dst, size_t cap) {
    if (n<8) return 0;
    return misa77::decompress_portable(src,n,dst,cap);
}

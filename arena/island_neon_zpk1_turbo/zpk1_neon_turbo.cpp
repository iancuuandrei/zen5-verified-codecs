#include "zpk1_decode.hpp"
#include "zpk1_encode.hpp"

extern "C" {

__attribute__((visibility("default")))
size_t codec_encode(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, int level) {
    if (!src || !dst || n == 0) return 0;
    return zpk1::zpk1_encode(src, n, dst, cap, level);
}

__attribute__((visibility("default")))
size_t codec_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t cap) {
    if (!src || !dst || n < 20 || cap == 0) return 0;
    size_t out_len = 0;
    if (!zpk1::zpk1_decode_avx512(src, n, dst, cap, out_len)) return 0;
    return out_len;
}

} // extern "C"

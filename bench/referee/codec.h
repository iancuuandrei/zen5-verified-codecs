#pragma once
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
/* Nonempty whole-file blocks. Return bytes written or zero to reject.
   decode capacity is the exact original length. Do not retain buffers.
   The referee supplies up to 2*input_length+65536 bytes for encoding. */
size_t codec_encode(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, int level);
size_t codec_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t cap);
#ifdef __cplusplus
}
#endif

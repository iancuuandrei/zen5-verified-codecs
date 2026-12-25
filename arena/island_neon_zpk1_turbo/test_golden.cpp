#include "zpk1_decode.hpp"
#include "zpk1_encode.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>

static std::vector<uint8_t> read_file_bytes(const std::string &path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) {
        std::fprintf(stderr, "FATAL: cannot open %s\n", path.c_str());
        std::exit(2);
    }
    return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)),
                                 std::istreambuf_iterator<char>());
}

static std::string to_hex64(uint64_t v) {
    char buf[17];
    std::snprintf(buf, sizeof(buf), "%016llx", (unsigned long long)v);
    return std::string(buf);
}

// Allocate buffer placed IMMEDIATELY before a PROT_NONE guard page!
struct GuardBuf {
    uint8_t *base = nullptr;
    size_t map_len = 0;
    uint8_t *ptr = nullptr;
    size_t len = 0;

    explicit GuardBuf(size_t n) : len(n) {
        size_t pg = (size_t)sysconf(_SC_PAGESIZE);
        size_t data_pages = (n + pg - 1) / pg;
        if (data_pages == 0) data_pages = 1;
        map_len = (data_pages + 1) * pg;
        void *m = mmap(nullptr, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (m == MAP_FAILED) { std::perror("mmap"); std::exit(2); }
        base = (uint8_t *)m;
        if (mprotect(base + data_pages * pg, pg, PROT_NONE) != 0) {
            std::perror("mprotect"); std::exit(2);
        }
        ptr = base + data_pages * pg - n;
    }
    ~GuardBuf() {
        if (base) munmap(base, map_len);
    }
};

// Minimal JSON field extractor for golden_vectors.json lines
static bool extract_str(const std::string &line, const std::string &key, std::string &out) {
    std::string pat = "\"" + key + "\": \"";
    size_t p = line.find(pat);
    if (p == std::string::npos) return false;
    p += pat.size();
    size_t q = line.find('"', p);
    if (q == std::string::npos) return false;
    out = line.substr(p, q - p);
    return true;
}

static bool extract_num(const std::string &line, const std::string &key, uint64_t &out) {
    std::string pat = "\"" + key + "\": ";
    size_t p = line.find(pat);
    if (p == std::string::npos) return false;
    p += pat.size();
    char *end = nullptr;
    out = std::strtoull(line.c_str() + p, &end, 10);
    return end != line.c_str() + p;
}

int main(int argc, char **argv) {
    std::string lean_dir = (argc > 1) ? argv[1] : "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/lean";
    std::ifstream jf(lean_dir + "/golden_vectors.json");
    if (!jf) {
        std::fprintf(stderr, "Cannot open %s/golden_vectors.json\n", lean_dir.c_str());
        return 2;
    }

    enum Section { NONE, VECTORS, MALFORMED, MUTATIONS };
    Section sec = NONE;

    int vec_ok = 0, vec_fail = 0;
    int mal_ok = 0, mal_fail = 0;
    int mut_ok = 0, mut_fail = 0;
    int rt_ok  = 0, rt_fail  = 0;

    std::string cached_base_path;
    std::vector<uint8_t> cached_base_data;

    std::string line;
    while (std::getline(jf, line)) {
        if (line.find("\"vectors\":") != std::string::npos) { sec = VECTORS; continue; }
        if (line.find("\"malformed\":") != std::string::npos) { sec = MALFORMED; continue; }
        if (line.find("\"mutations\":") != std::string::npos) { sec = MUTATIONS; continue; }
        if (line.find('{') == std::string::npos) continue;

        if (sec == VECTORS) {
            std::string name, raw_file, zpk_file, raw_fnv;
            uint64_t raw_size = 0;
            if (!extract_str(line, "name", name)) continue;
            extract_str(line, "raw_file", raw_file);
            extract_str(line, "zpk_file", zpk_file);
            extract_str(line, "raw_fnv1a64", raw_fnv);
            extract_num(line, "raw_size", raw_size);

            auto raw = read_file_bytes(lean_dir + "/" + raw_file);
            auto zpk = read_file_bytes(lean_dir + "/" + zpk_file);

            // Guard-page protected decode test (BOTH scalar and AVX-512!)
            GuardBuf gsrc(zpk.size());
            if (!zpk.empty()) std::memcpy(gsrc.ptr, zpk.data(), zpk.size());
            GuardBuf gdst_avx(raw.size());
            GuardBuf gdst_sca(raw.size());

            size_t out_avx = 0, out_sca = 0;
            bool ok_avx = zpk1::zpk1_decode_avx512(gsrc.ptr, zpk.size(), gdst_avx.ptr, raw.size(), out_avx);
            bool ok_sca = zpk1::zpk1_decode_scalar(gsrc.ptr, zpk.size(), gdst_sca.ptr, raw.size(), out_sca);

            bool pass = ok_avx && ok_sca && out_avx == raw.size() && out_sca == raw.size() &&
                        (raw.empty() || (std::memcmp(gdst_avx.ptr, raw.data(), raw.size()) == 0 &&
                                         std::memcmp(gdst_sca.ptr, raw.data(), raw.size()) == 0)) &&
                        to_hex64(zpk1::fnv1a64(gdst_avx.ptr, out_avx)) == raw_fnv;
            if (pass) {
                ++vec_ok;
            } else {
                ++vec_fail;
                std::fprintf(stderr, "FAIL vector %s: ok_avx=%d ok_sca=%d out=%zu/%zu\n",
                             name.c_str(), (int)ok_avx, (int)ok_sca, out_avx, raw.size());
            }

            // Roundtrip test at Levels 1, 3, 6 (with guard-page protected decode!)
            for (int lvl : {1, 3, 6}) {
                std::vector<uint8_t> enc(raw.size() * 2 + 65536);
                size_t elen = zpk1::zpk1_encode(raw.data(), raw.size(), enc.data(), enc.size(), lvl);
                GuardBuf genc(elen);
                if (elen) std::memcpy(genc.ptr, enc.data(), elen);
                GuardBuf grt(raw.size());
                GuardBuf grt_s(raw.size());
                size_t dlen = 0, dlen_s = 0;
                bool ok1 = elen > 0 && zpk1::zpk1_decode_avx512(genc.ptr, elen, grt.ptr, raw.size(), dlen);
                bool ok2 = elen > 0 && zpk1::zpk1_decode_scalar(genc.ptr, elen, grt_s.ptr, raw.size(), dlen_s);
                bool rpass = ok1 && ok2 && dlen == raw.size() && dlen_s == raw.size() &&
                             (raw.empty() || (std::memcmp(grt.ptr, raw.data(), raw.size()) == 0 &&
                                              std::memcmp(grt_s.ptr, raw.data(), raw.size()) == 0));
                if (rpass) {
                    ++rt_ok;
                } else {
                    ++rt_fail;
                    std::fprintf(stderr, "FAIL roundtrip %s lvl=%d: elen=%zu ok1=%d ok2=%d dlen=%zu/%zu\n",
                                 name.c_str(), lvl, elen, (int)ok1, (int)ok2, dlen, raw.size());
                }
            }
        } else if (sec == MALFORMED) {
            std::string name, zpk_file, result, raw_fnv;
            uint64_t raw_size = 0;
            if (!extract_str(line, "name", name)) continue;
            extract_str(line, "zpk_file", zpk_file);
            extract_str(line, "result", result);
            bool expect_ok = (result == "ok");
            if (expect_ok) {
                extract_num(line, "raw_size", raw_size);
                extract_str(line, "raw_fnv1a64", raw_fnv);
            }

            auto zpk = read_file_bytes(lean_dir + "/" + zpk_file);
            GuardBuf gsrc(zpk.size());
            if (!zpk.empty()) std::memcpy(gsrc.ptr, zpk.data(), zpk.size());
            size_t cap = expect_ok ? (size_t)raw_size : 1048576;
            GuardBuf gdst_avx(cap);
            GuardBuf gdst_sca(cap);

            size_t out_avx = 0, out_sca = 0;
            bool ok_avx = zpk1::zpk1_decode_avx512(gsrc.ptr, zpk.size(), gdst_avx.ptr, cap, out_avx);
            bool ok_sca = zpk1::zpk1_decode_scalar(gsrc.ptr, zpk.size(), gdst_sca.ptr, cap, out_sca);

            bool pass = (ok_avx == expect_ok) && (ok_sca == expect_ok);
            if (pass && expect_ok) {
                pass = (out_avx == raw_size) && (out_sca == raw_size) &&
                       to_hex64(zpk1::fnv1a64(gdst_avx.ptr, out_avx)) == raw_fnv &&
                       to_hex64(zpk1::fnv1a64(gdst_sca.ptr, out_sca)) == raw_fnv;
            }
            if (pass) {
                ++mal_ok;
            } else {
                ++mal_fail;
                std::fprintf(stderr, "FAIL malformed %s: expect=%d avx=%d sca=%d\n",
                             name.c_str(), (int)expect_ok, (int)ok_avx, (int)ok_sca);
            }
        } else if (sec == MUTATIONS) {
            std::string base, result, raw_fnv;
            uint64_t offset = 0, xval = 0, raw_size = 0;
            if (!extract_str(line, "base", base)) continue;
            extract_num(line, "offset", offset);
            extract_num(line, "xor", xval);
            extract_str(line, "result", result);
            bool expect_ok = (result == "ok");
            if (expect_ok) {
                extract_num(line, "raw_size", raw_size);
                extract_str(line, "raw_fnv1a64", raw_fnv);
            }

            if (base != cached_base_path) {
                cached_base_path = base;
                cached_base_data = read_file_bytes(lean_dir + "/" + base);
            }
            std::vector<uint8_t> mut = cached_base_data;
            mut[(size_t)offset] ^= (uint8_t)xval;

            size_t cap = expect_ok ? (size_t)raw_size : 524288;
            static std::vector<uint8_t> dst_avx, dst_sca;
            dst_avx.resize(cap);
            dst_sca.resize(cap);

            size_t out_avx = 0, out_sca = 0;
            bool ok_avx = zpk1::zpk1_decode_avx512(mut.data(), mut.size(), dst_avx.data(), cap, out_avx);
            bool ok_sca = zpk1::zpk1_decode_scalar(mut.data(), mut.size(), dst_sca.data(), cap, out_sca);

            bool pass = (ok_avx == expect_ok) && (ok_sca == expect_ok);
            if (pass && expect_ok) {
                pass = (out_avx == raw_size) && (out_sca == raw_size) &&
                       to_hex64(zpk1::fnv1a64(dst_avx.data(), out_avx)) == raw_fnv &&
                       to_hex64(zpk1::fnv1a64(dst_sca.data(), out_sca)) == raw_fnv;
            }
            if (pass) {
                ++mut_ok;
            } else {
                ++mut_fail;
                std::fprintf(stderr, "FAIL mutation %s@%llu^%llu: expect=%d avx=%d(sz=%zu) sca=%d(sz=%zu)\n",
                             base.c_str(), (unsigned long long)offset, (unsigned long long)xval,
                             (int)expect_ok, (int)ok_avx, out_avx, (int)ok_sca, out_sca);
                if (mut_fail >= 20) break;
            }
        }
    }

    std::printf("=== ZPK1-Turbo Golden Verification Report ===\n");
    std::printf("Valid vectors : %d PASS / %d FAIL\n", vec_ok, vec_fail);
    std::printf("Malformed+ctrl: %d PASS / %d FAIL\n", mal_ok, mal_fail);
    std::printf("Mutations     : %d PASS / %d FAIL\n", mut_ok, mut_fail);
    std::printf("Roundtrip 1/3/6: %d PASS / %d FAIL\n", rt_ok, rt_fail);
    return (vec_fail + mal_fail + mut_fail + rt_fail) == 0 ? 0 : 1;
}

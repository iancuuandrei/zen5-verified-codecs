// Comprehensive Verification & Guard-Page Test Harness for NeonZ5 (neonz5_neon.so)
// 1. Decodes ALL 12 Lean 4 golden vectors (.zpk -> .bin) under PROT_NONE guard pages
// 2. Rejects ALL 10 Lean negative test cases + synthetic mutations under PROT_NONE guard pages
// 3. Round-trips C++ codec_encode (levels 1, 3, 6) on all non-empty vectors & saves .zpk for Lean cross-check
// 4. Local Silesia benchmark & per-file breakdown (ratio + encode/decode MB/s)

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <filesystem>
#include <fstream>
#include <string>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>

#include "codec.h"

namespace fs = std::filesystem;

using DecodeExFn = int64_t (*)(const uint8_t*, size_t, uint8_t*, size_t);

struct GuardBuf {
    size_t page = static_cast<size_t>(sysconf(_SC_PAGESIZE));
    size_t len = 0, prefix = 0;
    uint8_t* base = nullptr;
    uint8_t* ptr = nullptr;

    explicit GuardBuf(size_t n) {
        len = ((n + 64 + page - 1) / page + 2) * page;
        base = static_cast<uint8_t*>(mmap(nullptr, len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
        if (base == MAP_FAILED) { perror("mmap"); std::exit(2); }
        if (mprotect(base + page, len - 2 * page, PROT_READ | PROT_WRITE) != 0) { perror("mprotect"); std::exit(2); }
        ptr = base + len - page - n;
        prefix = static_cast<size_t>(ptr - (base + page));
        std::memset(base + page, 0xA5, len - 2 * page);
    }
    void freeze() {
        if (mprotect(base + page, len - 2 * page, PROT_READ) != 0) { perror("freeze"); std::exit(2); }
    }
    bool prefix_intact() const {
        for (size_t i = 0; i < prefix; ++i) {
            if (base[page + i] != 0xA5) return false;
        }
        return true;
    }
    ~GuardBuf() { if (base) munmap(base, len); }
};

static std::vector<uint8_t> read_file(const fs::path& p) {
    std::ifstream f(p, std::ios::binary);
    if (!f) { std::fprintf(stderr, "Cannot open %s\n", p.c_str()); std::exit(1); }
    f.seekg(0, std::ios::end);
    size_t sz = static_cast<size_t>(f.tellg());
    f.seekg(0, std::ios::beg);
    std::vector<uint8_t> buf(sz);
    if (sz > 0) f.read(reinterpret_cast<char*>(buf.data()), sz);
    return buf;
}

static void write_file(const fs::path& p, const uint8_t* data, size_t n) {
    std::ofstream f(p, std::ios::binary);
    if (!f) { std::fprintf(stderr, "Cannot write %s\n", p.c_str()); std::exit(1); }
    if (n > 0) f.write(reinterpret_cast<const char*>(data), n);
}

int main(int argc, char** argv) {
    const char* so_path = (argc > 1) ? argv[1] : "./neonz5_neon.so";
    bool run_silesia = (argc > 2 && std::string(argv[2]) == "--silesia");

    void* lib = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    if (!lib) { std::fprintf(stderr, "dlopen failed: %s\n", dlerror()); return 1; }
    auto fn_enc   = reinterpret_cast<decltype(&codec_encode)>(dlsym(lib, "codec_encode"));
    auto fn_dec   = reinterpret_cast<decltype(&codec_decode)>(dlsym(lib, "codec_decode"));
    auto fn_decex = reinterpret_cast<DecodeExFn>(dlsym(lib, "neonz5_decode_ex"));
    if (!fn_enc || !fn_dec || !fn_decex) { std::fprintf(stderr, "dlsym failed\n"); return 1; }

    const fs::path vec_dir = "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/competitors/neon_lean/vectors";
    const std::vector<std::string> names = {
        "01_empty",
        "02_one_byte",
        "03_rle_const_block",
        "04_rle_offset_1_lz",
        "05_rle_offset_3_lz",
        "06_rle_offset_16_lz",
        "07_incompressible_random",
        "08_random_force_lz",
        "09_text_code_json",
        "10_rans32_skewed_literals",
        "11_short_offset_rle_hi",
        "12_multi_block_150k"
    };

    std::printf("=== 1. Lean 4 Golden Vector Verification (Guard-Paged) ===\n");
    int golden_pass = 0;
    fs::create_directories("tmp/crosscheck");

    for (const auto& name : names) {
        auto raw = read_file(vec_dir / (name + ".bin"));
        auto zpk = read_file(vec_dir / (name + ".zpk"));

        GuardBuf gsrc(zpk.size()), gdst(raw.size());
        if (!zpk.empty()) std::memcpy(gsrc.ptr, zpk.data(), zpk.size());
        gsrc.freeze();

        int64_t r = fn_decex(gsrc.ptr, zpk.size(), gdst.ptr, raw.size());
        if (!gdst.prefix_intact()) {
            std::printf("[FAIL] %s: prefix canary corrupted!\n", name.c_str());
            return 1;
        }
        if (r != static_cast<int64_t>(raw.size())) {
            std::printf("[FAIL] %s: decode returned %lld expected %zu\n", name.c_str(), (long long)r, raw.size());
            return 1;
        }
        if (!raw.empty() && std::memcmp(gdst.ptr, raw.data(), raw.size()) != 0) {
            std::printf("[FAIL] %s: decoded bytes mismatch!\n", name.c_str());
            return 1;
        }
        // Also test codec_decode on non-empty vectors
        if (!raw.empty()) {
            size_t cr = fn_dec(gsrc.ptr, zpk.size(), gdst.ptr, raw.size());
            if (cr != raw.size() || std::memcmp(gdst.ptr, raw.data(), raw.size()) != 0) {
                std::printf("[FAIL] %s: codec_decode mismatch!\n", name.c_str());
                return 1;
            }
        }
        golden_pass++;
        std::printf("[PASS golden] %-26s raw=%6zuB  lean_zpk=%6zuB\n", name.c_str(), raw.size(), zpk.size());

        // Test C++ encoder round-trip at levels 1, 3, 6 & save streams for Lean decoder cross-check
        if (!raw.empty()) {
            for (int lv : {1, 3, 6}) {
                size_t cap = raw.size() * 2 + 65536;
                std::vector<uint8_t> enc(cap);
                size_t elen = fn_enc(raw.data(), raw.size(), enc.data(), cap, lv);
                if (elen == 0) {
                    std::printf("[FAIL] %s L%d encode returned 0!\n", name.c_str(), lv);
                    return 1;
                }
                enc.resize(elen);
                GuardBuf egsrc(elen), egdst(raw.size());
                std::memcpy(egsrc.ptr, enc.data(), elen);
                egsrc.freeze();
                size_t dlen = fn_dec(egsrc.ptr, elen, egdst.ptr, raw.size());
                if (!egdst.prefix_intact() || dlen != raw.size() || std::memcmp(egdst.ptr, raw.data(), raw.size()) != 0) {
                    std::printf("[FAIL] %s L%d round-trip failed (dlen=%zu vs %zu)!\n", name.c_str(), lv, dlen, raw.size());
                    return 1;
                }
                // Save for Lean cross-check
                write_file(fs::path("tmp/crosscheck") / (name + "_L" + std::to_string(lv) + ".zpk"), enc.data(), elen);
            }
        }
    }
    std::printf("Golden vectors passed: %d / %zu\n\n", golden_pass, names.size());

    std::printf("=== 2. Malformed & Guard-Page Fuzz Rejection Tests ===\n");
    auto sample_raw = read_file(vec_dir / "10_rans32_skewed_literals.bin");
    auto sample_zpk = read_file(vec_dir / "10_rans32_skewed_literals.zpk");

    std::vector<std::pair<std::string, std::vector<uint8_t>>> negs = {
        {"empty", {}},
        {"trunc_8", {sample_zpk.begin(), sample_zpk.begin() + 8}},
        {"bad_magic", {0x00,0x35,0x50,0x4B, 1,0,0,0, 0,0,0,0,0,0,0,0}},
        {"bad_version", {0x5A,0x35,0x50,0x4B, 99,0,0,0, 0,0,0,0,0,0,0,0}},
        {"bad_flags", {0x5A,0x35,0x50,0x4B, 1,0x7F,0,0, 0,0,0,0,0,0,0,0}},
        {"bad_reserved", {0x5A,0x35,0x50,0x4B, 1,0,1,0, 0,0,0,0,0,0,0,0}},
        {"invalid_btype", {0x5A,0x35,0x50,0x4B, 1,0,0,0, 4,0,0,0,0,0,0,0, 0x99, 3, 0}},
        {"lz_zero_offset", {0x5A,0x35,0x50,0x4B, 1,0,0,0, 4,0,0,0,0,0,0,0, 2,3,0, 0, 1,0, 1,0,0,0, 0,0,0,0, 0,0,0,0, 0x41,0x10,0x00,0x00}},
        {"lz_oob_offset",  {0x5A,0x35,0x50,0x4B, 1,0,0,0, 4,0,0,0,0,0,0,0, 2,3,0, 0, 1,0, 1,0,0,0, 0,0,0,0, 0,0,0,0, 0x41,0x10,0x05,0x00}},
    };
    {
        auto tg = sample_zpk; tg.push_back(0xAA);
        negs.push_back({"trailing_garbage", tg});
        auto tb = sample_zpk; tb.pop_back();
        negs.push_back({"truncated_body", tb});
    }

    for (const auto& [cname, bad] : negs) {
        GuardBuf gsrc(bad.size()), gdst(sample_raw.size());
        if (!bad.empty()) std::memcpy(gsrc.ptr, bad.data(), bad.size());
        gsrc.freeze();
        int64_t r = fn_decex(gsrc.ptr, bad.size(), gdst.ptr, sample_raw.size());
        if (!gdst.prefix_intact() || r >= 0) {
            std::printf("[FAIL negative] %s unexpectedly accepted (r=%lld)!\n", cname.c_str(), (long long)r);
            return 1;
        }
    }

    // Mutate every golden vector with truncations + bit flips + oversized headers under guard pages
    int mut_total = 0, mut_rejected = 0;
    for (const auto& name : names) {
        auto raw = read_file(vec_dir / (name + ".bin"));
        auto zpk = read_file(vec_dir / (name + ".zpk"));
        if (raw.empty()) continue;
        for (size_t cut : {size_t(0), size_t(7), zpk.size() / 2, zpk.size() - 1}) {
            if (cut >= zpk.size()) continue;
            GuardBuf gs(cut), gd(raw.size());
            if (cut > 0) std::memcpy(gs.ptr, zpk.data(), cut);
            gs.freeze();
            size_t r = fn_dec(gs.ptr, cut, gd.ptr, raw.size());
            if (!gd.prefix_intact() || r > raw.size()) { std::printf("Guard FAIL trunc\n"); return 1; }
            mut_total++;
            if (r == 0) mut_rejected++;
        }
        for (int f = 0; f < 8; ++f) {
            auto m = zpk;
            size_t idx = (static_cast<size_t>(f) * 997 + 13) % m.size();
            m[idx] ^= static_cast<uint8_t>(1u << (f & 7));
            GuardBuf gs(m.size()), gd(raw.size());
            std::memcpy(gs.ptr, m.data(), m.size());
            gs.freeze();
            size_t r = fn_dec(gs.ptr, m.size(), gd.ptr, raw.size());
            if (!gd.prefix_intact() || r > raw.size()) { std::printf("Guard FAIL flip\n"); return 1; }
            mut_total++;
            if (r == 0) mut_rejected++;
        }
    }
    std::printf("[PASS negative] All %zu explicit negatives rejected + %d/%d guard-paged mutations cleanly rejected (0 crashes)!\n\n",
                negs.size(), mut_rejected, mut_total);

    if (run_silesia) {
        const fs::path sil_dir = "/mnt/d/tri-model-blitz/01-codec-lean4-avx512/bench/corpora/silesia";
        std::vector<std::string> files = {
            "dickens","mozilla","mr","nci","ooffice","osdb",
            "reymont","samba","sao","webster","x-ray","xml"
        };
        std::vector<std::vector<uint8_t>> raw_files;
        for (const auto& fn : files) raw_files.push_back(read_file(sil_dir / fn));

        for (int lv : {1, 3, 6}) {
            std::printf("=== Silesia Local Profile: Level %d ===\n", lv);
            size_t tot_raw = 0, tot_cmp = 0;
            double tot_enc_ns = 0, tot_dec_ns = 0;
            for (size_t fi = 0; fi < files.size(); ++fi) {
                const auto& raw = raw_files[fi];
                size_t cap = raw.size() * 2 + 65536;
                std::vector<uint8_t> cmp(cap);
                auto e0 = std::chrono::steady_clock::now();
                size_t clen = fn_enc(raw.data(), raw.size(), cmp.data(), cap, lv);
                auto e1 = std::chrono::steady_clock::now();
                if (clen == 0) { std::printf("Encode FAIL on %s L%d\n", files[fi].c_str(), lv); return 1; }
                cmp.resize(clen);
                double ens = static_cast<double>(std::chrono::duration_cast<std::chrono::nanoseconds>(e1 - e0).count());

                std::vector<uint8_t> dec(raw.size());
                // Warmup + verify
                size_t dlen = fn_dec(cmp.data(), clen, dec.data(), raw.size());
                if (dlen != raw.size() || std::memcmp(dec.data(), raw.data(), raw.size()) != 0) {
                    std::printf("DECODE VERIFY FAIL on %s L%d (dlen=%zu vs %zu)!\n", files[fi].c_str(), lv, dlen, raw.size());
                    return 1;
                }
                // 3 timed passes
                double best_dns = 1e18;
                for (int p = 0; p < 3; ++p) {
                    auto d0 = std::chrono::steady_clock::now();
                    volatile size_t r = fn_dec(cmp.data(), clen, dec.data(), raw.size());
                    auto d1 = std::chrono::steady_clock::now();
                    if (r != raw.size()) return 1;
                    double dns = static_cast<double>(std::chrono::duration_cast<std::chrono::nanoseconds>(d1 - d0).count());
                    if (dns < best_dns) best_dns = dns;
                }
                tot_raw += raw.size();
                tot_cmp += clen;
                tot_enc_ns += ens;
                tot_dec_ns += best_dns;
                std::printf("  %-10s raw=%8zu  cmp=%8zu  ratio=%.3fx  enc=%6.1f MB/s  dec=%7.1f MB/s\n",
                            files[fi].c_str(), raw.size(), clen,
                            static_cast<double>(raw.size()) / clen,
                            1000.0 * raw.size() / ens,
                            1000.0 * raw.size() / best_dns);
            }
            std::printf("  TOTAL L%-2d  raw=%9zu cmp=%9zu ratio=%.4fx  enc=%6.1f MB/s  dec=%7.1f MB/s\n\n",
                        lv, tot_raw, tot_cmp,
                        static_cast<double>(tot_raw) / tot_cmp,
                        1000.0 * tot_raw / tot_enc_ns,
                        1000.0 * tot_raw / tot_dec_ns);
        }
    }

    dlclose(lib);
    return 0;
}

#include "zpk1_encode.hpp"
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>

int main(int argc, char **argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: zpk1_encode_file IN OUT LEVEL\n");
        return 2;
    }
    int level = std::atoi(argv[3]);
    std::ifstream in(argv[1], std::ios::binary);
    if (!in) { std::perror(argv[1]); return 2; }
    std::vector<uint8_t> raw((std::istreambuf_iterator<char>(in)),
                              std::istreambuf_iterator<char>());
    std::vector<uint8_t> dst(raw.size() * 2 + 65536);
    size_t elen = zpk1::zpk1_encode(raw.data(), raw.size(), dst.data(), dst.size(), level);
    if (elen == 0) {
        std::fprintf(stderr, "encode failed\n");
        return 1;
    }
    std::ofstream out(argv[2], std::ios::binary);
    if (!out) { std::perror(argv[2]); return 2; }
    out.write((const char *)dst.data(), (std::streamsize)elen);
    return 0;
}

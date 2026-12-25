#pragma once
#include "worker.hpp"
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <memory>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <sstream>
namespace fs = std::filesystem;

static string quote(const string &src) {
    std::ostringstream s;
    s << '"';
    for (unsigned char ch:src) {
        if (ch=='"' || ch=='\\') s << '\\' << ch;
        else if (ch<32) s << "\\u" << std::hex << std::setw(4) << std::setfill('0') << unsigned(ch);
        else s << ch;
    }
    s << '"';
    return s.str();
}

static Bytes load(const fs::path &path) {
    std::ifstream in(path, std::ios::binary|std::ios::ate);
    in.exceptions(std::ios::failbit|std::ios::badbit);
    auto n=in.tellg();
    need(n>=0 && n<=512*1024*1024,"file size outside referee limits");
    Bytes data((size_t)n);
    in.seekg(0);
    if (n) in.read((char*)data.data(),n);
    return data;
}

static string read_text(const fs::path &path) {
    auto bytes=load(path);
    return string(bytes.begin(),bytes.end());
}

static void save(const fs::path &path, const string &data) {
    std::ofstream out(path,std::ios::binary);
    out.exceptions(std::ios::failbit|std::ios::badbit);
    out.write(data.data(),data.size());
    out.close();
}

static string sha(View bytes) {
    unsigned char hash[EVP_MAX_MD_SIZE];
    unsigned n=0;
    need(EVP_Digest(bytes.data(),bytes.size(),hash,&n,EVP_sha256(),nullptr)==1,"SHA-256");
    std::ostringstream s;
    for (unsigned i=0;i<n;++i) s << std::hex << std::setw(2) << std::setfill('0') << unsigned(hash[i]);
    return s.str();
}
static string file_sha(const fs::path &p) { return sha(load(p)); }

// An ephemeral P-256 key is created after the last worker exits. The private
// key never leaves memory. Retain the report or public-key fingerprint externally.
static void sign_report(const fs::path &path, const string &data) {
    auto key=std::unique_ptr<EVP_PKEY,decltype(&EVP_PKEY_free)>(
        EVP_PKEY_Q_keygen(nullptr,nullptr,"EC","prime256v1"),EVP_PKEY_free);
    auto ctx=std::unique_ptr<EVP_MD_CTX,decltype(&EVP_MD_CTX_free)>(EVP_MD_CTX_new(),EVP_MD_CTX_free);
    auto pub=std::unique_ptr<BIO,decltype(&BIO_free)>(BIO_new(BIO_s_mem()),BIO_free);
    need(key && ctx && pub && PEM_write_bio_PUBKEY(pub.get(),key.get())==1,"key generation");
    char *pem=nullptr;
    auto length=BIO_get_mem_data(pub.get(),&pem);
    size_t n=0;
    auto *buf=(const unsigned char*)data.data();
    need(EVP_DigestSignInit(ctx.get(),nullptr,EVP_sha256(),nullptr,key.get())==1 &&
         EVP_DigestSign(ctx.get(),nullptr,&n,buf,data.size())==1,"sign init");
    Bytes sig(n);
    need(EVP_DigestSign(ctx.get(),sig.data(),&n,buf,data.size())==1,"sign");
    need(EVP_DigestVerifyInit(ctx.get(),nullptr,EVP_sha256(),nullptr,key.get())==1 &&
         EVP_DigestVerify(ctx.get(),sig.data(),n,buf,data.size())==1,"signature self-test");
    save(path.string()+".pub.pem",string(pem,length));
    save(path.string()+".sig",string((char*)sig.data(),n));
    save(path,data);
    auto hash=file_sha(path);
    need(read_text(path)==data,"report readback");
    save(path.string()+".sha256",hash+"  "+path.filename().string()+"\n");
    std::cout << "report_sha256 " << hash << "\npublic_key_sha256 " << file_sha(path.string()+".pub.pem") << "\n";
}

struct File {
    string corpus, name, hash;
};
static const string seal_sha="1df77a00a55dfa5a82b22a55443b8bef0b45b1f1ba57d1a214c6af7dee867ec7";

static std::vector<File> inventory(const fs::path &root, const string &suite) {
    if (suite=="smoke") return {{"smoke","fixture",""}};
    auto seals=root/"seals.sha256";
    need(file_sha(seals)==seal_sha,"seal file mismatch");
    std::vector<File> files;
    for (string corpus:{"silesia","holdout_sealed"}) {
        if (suite!="all" && suite!=corpus) continue;
        auto mf=root/(corpus+".sha256");
        need(read_text(seals).find(file_sha(mf)+"  "+corpus+".sha256\n")!=string::npos,"manifest mismatch");
        std::istringstream lines(read_text(mf));
        size_t count=0;
        string hash,name;
        while (lines>>hash>>name) {
            auto path=root/corpus/name;
            need(!fs::is_symlink(path) && fs::is_regular_file(path), "missing or symlinked input");
            files.push_back({corpus,name,hash});
            ++count;
        }
        size_t actual=0;
        for ([[maybe_unused]] auto &item:fs::directory_iterator(root/corpus)) ++actual;
        need(count==(corpus=="silesia"?12:7) && actual==count,"corpus count changed");
    }
    need(!files.empty(),"unknown suite");
    return files;
}

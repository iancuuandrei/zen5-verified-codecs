// WSL/Linux C++20 codec referee. See README.md for the two adapter protocols.
#include <iostream>
#include "seal.hpp"
#include <immintrin.h>
#include <map>
#include <optional>

struct Options {
    Target candidate{};
    std::optional<Target> oracle;
    string suite="all", report;
    int cpu=0, passes=5, level=1, timeout_ms=5000, encode_timeout_ms=300000;
    int flips=4;
};

static Options options(int argc,char **argv) {
    Options o;
    for (int i=1;i<argc;i+=2) {
        string arg=argv[i];
        need(i+1<argc,"expected flag-value pairs");
        string val=argv[i+1];
        if (arg=="--lib" || arg=="--cli") {
            need(o.candidate.path.empty(),"choose one codec");
            o.candidate={fs::canonical(val).string(),arg=="--cli"};
        } else if (arg=="--oracle" || arg=="--oracle-cli") {
            need(!o.oracle,"choose one oracle");
            o.oracle=Target{fs::canonical(val).string(),arg=="--oracle-cli"};
        } else if (arg=="--level") o.level=std::stoi(val);
        else if (arg=="--suite") o.suite=val;
        else if (arg=="--report") o.report=val;
        else if (arg=="--cpu") o.cpu=std::stoi(val);
        else if (arg=="--passes") o.passes=std::stoi(val);
        else if (arg=="--flips") o.flips=std::stoi(val);
        else if (arg=="--timeout-ms") o.timeout_ms=std::stoi(val);
        else if (arg=="--encode-timeout-ms") o.encode_timeout_ms=std::stoi(val);
        else throw std::runtime_error("unknown flag "+arg);
    }
    need(!o.report.empty() && !o.candidate.path.empty(),"supply --report <path> and --lib or --cli <path>");
    need(o.cpu>=0 && o.cpu<CPU_SETSIZE && o.passes>=3 && o.passes<=100 &&
         o.timeout_ms>=1 && o.timeout_ms<=3600000 && o.encode_timeout_ms>=1 &&
         o.encode_timeout_ms<=3600000 && o.flips>=1 && o.flips<=1024,"option out of range");
    for (string suffix:{"",".sig",".pub.pem",".sha256"})
        need(!fs::exists(o.report+suffix),"report exists, use a fresh path");
    return o;
}

static bool exact(View a, View b) {
    if (a.size()!=b.size()) return false;
    if (a.empty()) return true;
    size_t i=0;
    for (;i+64<=a.size();i+=64)
        if (_mm512_cmpneq_epi8_mask(_mm512_loadu_si512(a.data()+i),
                                   _mm512_loadu_si512(b.data()+i))) return false;
    return !memcmp(a.data()+i,b.data()+i,a.size()-i);
}

struct Totals {
    uint64_t raw=0, packed=0;
    std::vector<int64_t> times;
    size_t files=0, mutated=0, rejected=0, changed=0, identical=0, failed=0;
    void print(std::ostream &s) const {
        std::vector<double> speeds;
        s << "{\"files\":" << files << ",\"original_bytes\":" << raw << ",\"compressed_bytes\":" << packed
          << ",\"ratio\":" << (packed?double(raw)/packed:0) << ",\"decode_MB_s\":[";
        for (auto ns:times) {
            double v=1000.0*raw/ns;
            if (!speeds.empty()) s << ',';
            s << v;
            speeds.push_back(v);
        }
        s << "]";
        if (!speeds.empty()) {
            std::sort(speeds.begin(),speeds.end());
            auto q=[&](double f){
                double k=f*(speeds.size()-1);
                size_t i=size_t(k);
                return speeds[i]+(k-i)*(speeds[std::min(i+1,speeds.size()-1)]-speeds[i]);
            };
            s << ",\"median_MB_s\":" << q(.5) << ",\"min_MB_s\":" << q(0)
              << ",\"max_MB_s\":" << q(1) << ",\"iqr_MB_s\":" << q(.75)-q(.25);
        }
        s << ",\"mutations\":" << mutated << ",\"rejected\":" << rejected
          << ",\"accepted_changed\":" << changed << ",\"accepted_identical\":" << identical
          << ",\"failed_cases\":" << failed << "}";
    }
};

static void exercise(const Options &o, const File &f, const Bytes &raw, Totals &tot, std::ostream &s) {
    auto h=sha(raw);
    need(f.hash.empty() || h==f.hash,"input hash mismatch in "+f.name);
    auto encode=[&](const Target &t) {
        auto r=invoke(t,true,o.level,raw,2*raw.size()+65536,o.encode_timeout_ms);
        need(r.ok() && !r.data.empty(),"encode "+r.status+" in "+f.name);
        return std::move(r.data);
    };
    auto decode=[&](const Target &t, View src, uint8_t fill=0x5a) {
        return invoke(t,false,o.level,src,raw.size(),o.timeout_ms,fill);
    };
    auto verify=[&](const Result &r, string phase) {
        need(r.ok() && exact(r.data,raw) && sha(r.data)==h,phase+" "+r.status+" mismatch in "+f.name);
    };
    Bytes stream=encode(o.candidate);
    verify(decode(o.candidate,stream),"warmup");
    std::vector<int64_t> times;
    for (int p=0;p<o.passes;++p) {
        auto r=decode(o.candidate,stream,uint8_t(137+p));
        verify(r,"timed decode");
        need(r.ns>0,"invalid timing");
        times.push_back(r.ns);
    }
    if (o.oracle) {
        verify(decode(*o.oracle,stream),"oracle cross-decode");
        auto independent=encode(*o.oracle);
        verify(decode(*o.oracle,independent),"oracle self-check");
        verify(decode(o.candidate,independent),"candidate cross-decode");
    }
    ++tot.files;
    tot.raw+=raw.size();
    tot.packed+=stream.size();
    tot.times.resize(o.passes);
    s << "{\"corpus\":" << quote(f.corpus) << ",\"file\":" << quote(f.name)
      << ",\"sha256\":" << quote(h) << ",\"decoded_sha256\":" << quote(h)
      << ",\"compressed_sha256\":" << quote(sha(stream))
      << ",\"original_bytes\":" << raw.size() << ",\"compressed_bytes\":" << stream.size()
      << ",\"decode_ns\":[";
    for (int p=0;p<o.passes;++p) {
        if (p) s << ',';
        s << times[p];
        tot.times[p]+=times[p];
    }
    s << "],\"mutations\":[";
    bool first=true;
    auto run_case=[&](const string &name,View bytes) {
        auto r=decode(o.candidate,bytes);
        bool failed=!r.clean();
        if (!first) s << ',';
        first=false;
        ++tot.mutated;
        s << "{\"case\":" << quote(name) << ",\"status\":" << quote(r.status)
          << ",\"input_sha256\":" << quote(sha(bytes)) << ",\"output_bytes\":" << r.data.size();
        if (r.ok()) {
            if (exact(r.data,raw)) ++tot.identical; else ++tot.changed;
            s << ",\"output_sha256\":" << quote(sha(r.data));
        } else if (r.clean()) ++tot.rejected;
        if (o.oracle) {
            auto ref=decode(*o.oracle,bytes,0x33);
            failed|=!ref.clean() || r.status!=ref.status || (r.ok() && !exact(r.data,ref.data));
            s << ",\"oracle_status\":" << quote(ref.status);
            if (ref.ok()) s << ",\"oracle_sha256\":" << quote(sha(ref.data));
        }
        if (failed) ++tot.failed;
        s << ",\"pass\":" << (failed?"false":"true") << "}";
    };
    for (auto n:{size_t(0),std::min<size_t>(7,stream.size()-1),stream.size()/2,stream.size()-1})
        run_case("truncate-"+std::to_string(n),View(stream).first(n));
    uint64_t prng=0x76314d7574617465ULL ^ stream.size();
    for (int i=0;i<o.flips;++i) {
        prng=prng*6364136223846793005ULL+1442695040888963407ULL;
        size_t pos=(i==0?0:i==1?stream.size()-1:prng%stream.size());
        uint8_t bit=1u<<((prng>>32)&7);
        stream[pos]^=bit;
        run_case("xor-"+std::to_string(pos)+"-"+std::to_string(bit),stream);
        stream[pos]^=bit;
    }
    for (size_t offset:{0U,4U,8U}) {
        if (offset>=stream.size()) continue;
        auto corrupt=stream;
        size_t width=std::min<size_t>(offset?4:8,corrupt.size()-offset);
        std::fill_n(corrupt.begin()+offset,width,0xff);
        run_case("oversized-header-"+std::to_string(offset),corrupt);
    }
    s << "]}";
}

int main(int argc,char **argv) try {
    auto o=options(argc,argv);
    cpu_set_t mask;
    CPU_ZERO(&mask);
    CPU_SET(o.cpu,&mask);
    need(!sched_setaffinity(0,sizeof(mask),&mask) && sched_getcpu()==o.cpu,"pinning failed");
    auto exe=fs::canonical("/proc/self/exe"), dir=exe.parent_path(), root=dir.parent_path()/"corpora";
    auto self=file_sha("/proc/self/exe");
    need(read_text(dir/"referee_sha256.txt")==self+"  referee\n","referee binary hash mismatch");
    auto candidate=file_sha(o.candidate.path);
    auto oracle=o.oracle?file_sha(o.oracle->path):"";
    auto files=inventory(root,o.suite);
    string error;
    std::ostringstream s;
    s << std::setprecision(16) << "{\"version\":1,\"referee_sha256\":" << quote(self)
      << ",\"candidate_sha256\":" << quote(candidate) << ",\"oracle_sha256\":" << quote(oracle)
      << ",\"candidate\":" << quote(o.candidate.path) << ",\"oracle\":" << quote(o.oracle?o.oracle->path:"")
      << ",\"suite\":" << quote(o.suite) << ",\"corpus_seal_sha256\":" << quote(o.suite=="smoke"?"":seal_sha)
      << ",\"timing\":" << quote(o.candidate.cli?"CLI fork to exit":"library parent GO to reply")
      << ",\"level\":" << o.level << ",\"cpu\":" << o.cpu << ",\"passes\":" << o.passes
      << ",\"timeout_ms\":" << o.timeout_ms << ",\"encode_timeout_ms\":" << o.encode_timeout_ms
      << ",\"flips\":" << o.flips << ",\"started_unix\":" << time(nullptr) << ",\"files\":[";
    std::map<string,Totals> totals;
    size_t processed=0;
    try {
        for (const auto &f:files) {
            Bytes raw;
            if (f.corpus=="smoke") {
                raw.resize(131071);
                for (size_t i=0;i<raw.size();++i) raw[i]=uint8_t(i*7+(i/257)%93);
            } else raw=load(root/f.corpus/f.name);
            std::ostringstream record;
            exercise(o,f,raw,totals[f.corpus],record);
            if (processed++) s << ',';
            s << record.str();
            std::cerr << f.corpus << "/" << f.name << " complete\n";
        }
        need(candidate==file_sha(o.candidate.path) && (!o.oracle || oracle==file_sha(o.oracle->path))
             && self==file_sha(exe),"binary changed");
        for (auto &f:inventory(root,o.suite))
            if (!f.hash.empty()) need(file_sha(root/f.corpus/f.name)==f.hash,"corpus changed");
    } catch (const std::exception &e) { error=e.what(); }
    s << "],\"summary\":{";
    bool first=true;
    bool ok=processed==files.size() && error.empty();
    for (auto &[key,tot]:totals) {
        if (!first) s << ',';
        first=false;
        s << quote(key) << ':';
        tot.print(s);
        ok&=!tot.failed;
    }
    s << "},\"error\":" << quote(error) << ",\"finished_unix\":" << time(nullptr)
      << ",\"pass\":" << (ok?"true":"false") << "}\n";
    sign_report(o.report,s.str());
    if (!ok) std::cerr << "FAIL " << error << "\n";
    return ok?0:1;
} catch(const std::exception &e) {
    std::cerr << "referee: " << e.what() << "\n";
    return 2;
}

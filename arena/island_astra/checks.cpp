// Standalone sanitizer harness. The independent small-block oracle explicitly
// enumerates all earlier starts, every match length, and every literal gap.
#include "as64_avx512.cpp"
#include <cassert>
#include <random>
#include <span>

namespace test {
using Bytes=std::vector<uint8_t>;
using View=std::span<const uint8_t>;

unsigned optimal_size(View s) {
    unsigned n=s.size();
    std::vector<unsigned> costs(n+1,n), matches(n,n+100);
    costs[n]=0;
    for (unsigned i=n;i--;) {
        unsigned far=0, near=0;
        for (unsigned j=0;j<i;++j) {
            unsigned k=0;
            while (i+k<n && s[j+k]==s[i+k]) ++k;
            if (i-j<=256) near=std::max(near,k);
            else far=std::max(far,k);
        }
        for (unsigned k=4;k<=std::max(far,near);++k) {
            unsigned cost=costs[i+k]+2+(k>near)+(k>=19)+2*(k>=274);
            matches[i]=std::min(matches[i],cost);
        }
        unsigned v=n-i;
        for (unsigned j=i;j+4<=n;++j) {
            unsigned gap=j-i;
            v=std::min(v,matches[j]+gap+(gap>=7)+2*(gap>=262));
        }
        costs[i]=v;
    }
    return 12+std::min(n,8+costs[0]);
}

struct Reader {
    View s;
    unsigned byte() {
        if (s.empty()) throw 1;
        unsigned v=s[0]; s=s.subspan(1); return v;
    }
    unsigned word() { unsigned v=byte(); return v+256*byte(); }
    Reader take(size_t n) {
        if (s.size()<n) throw 1;
        View part=s.first(n); s=s.subspan(n); return {part};
    }
    unsigned extended(unsigned v,unsigned escape) {
        if (v!=escape) return v;
        unsigned x=byte(); return v+x+(x==255 ? word() : 0);
    }
};
bool reference(View packed,Bytes& out,unsigned cap) {
    try {
        Reader r{packed};
        if (r.word()!=0x5341 || r.word()!=0x3436) return false;
        while (true) {
            unsigned n=r.word(), p=r.word();
            if (!n) return !p && r.s.empty();
            if (p>n || n>cap-out.size()) return false;
            Reader b=r.take(p);
            if (p==n) { out.insert(out.end(),b.s.begin(),b.s.end()); continue; }
            unsigned c=b.word(),h=b.word(),x=b.word(),y=b.word();
            Reader t=b.take(c),lo=b.take(c),hi=b.take(h),lx=b.take(x),mx=b.take(y);
            size_t start=out.size();
            while (!t.s.empty()) {
                unsigned v=t.byte(),l=lx.extended(v%8,7),m=4+mx.extended(v/8%16,15);
                unsigned d=1+lo.byte();
                if (v>=128) { unsigned high=hi.byte(); if (!high) return false; d+=256*high; }
                if (out.size()-start+l+m>n) return false;
                for (unsigned i=0;i<l;++i) out.push_back(b.byte());
                if (d>out.size()-start) return false;
                for (unsigned i=0;i<m;++i) {
                    unsigned char value=out[out.size()-d];
                    out.push_back(value);
                }
            }
            if (!hi.s.empty() || !lx.s.empty() || !mx.s.empty()) return false;
            if (out.size()-start+b.s.size()!=n) return false;
            out.insert(out.end(),b.s.begin(),b.s.end());
        }
    } catch (int) { return false; }
}

int comparisons=0, optima=0, loops=0;
void compare(const Bytes& data,unsigned cap) {
    Bytes expected;
    bool ok=reference(data,expected,cap);
    // Exact allocations expose any overread in the optimized implementation.
    auto in=std::make_unique<uint8_t[]>(data.size());
    if (data.size()) std::copy(data.begin(),data.end(),in.get());
    Bytes actual(cap,0xa9);
    size_t v=codec_decode(in.get(),data.size(),actual.data(),cap);
    assert(v==(ok ? expected.size() : 0));
    if (ok) assert(std::equal(expected.begin(),expected.end(),actual.begin()));
    ++comparisons;
}
Bytes roundtrip(const Bytes& raw,int level,bool check=false) {
    Bytes wire(2*raw.size()+65536);
    size_t m=codec_encode(raw.data(),raw.size(),wire.data(),wire.size(),level);
    assert(m>0 && m<=raw.size()+4*((raw.size()+65534)/65535)+8);
    if (check && !raw.empty()) {
        assert(optimal_size(raw)==m);
        ++optima;
    }
    wire.resize(m);
    Bytes dst(raw.size());
    assert(codec_decode(wire.data(),m,dst.data(),dst.size())==raw.size());
    assert(dst==raw);
    compare(wire,raw.size());
    ++loops;
    return wire;
}

void word(Bytes& v,unsigned x) { v.push_back(x); v.push_back(x>>8); }
void extra(Bytes& v,unsigned x,unsigned esc) {
    if (x>=esc+255) { v.push_back(255);word(v,x-esc-255); }
    else if (x>=esc) v.push_back(x-esc);
}
std::mt19937 rng(0x41533634);
Bytes hand_made(unsigned k,unsigned& n) {
    Bytes t,lo,hi,lx,mx,lit;
    n=0;
    for (unsigned i=0;i<k;++i) {
        unsigned l=i ? rng()%10 : 1+rng()%512;
        if (rng()%43==0) l+=262+rng()%128;
        unsigned m=4+rng()%21;
        if (rng()%19==0) m+=274+rng()%1024;
        if (n+l+m>65535) break;
        unsigned d=1+rng()%std::min(n+l,(rng()%2) ? 64u : 65535u);
        t.push_back(std::min(l,7u)+8*std::min(m-4,15u)+(d>256?128:0));
        lo.push_back(d-1);
        if (d>256) hi.push_back((d-1)/256);
        extra(lx,l,7); extra(mx,m,19);
        for (unsigned j=0;j<l;++j) lit.push_back(rng());
        n+=l+m;
    }
    unsigned tail=std::min(65535-n,unsigned(rng()%80));
    n+=tail;
    lit.resize(lit.size()+tail,0xa5);
    Bytes p;
    word(p,t.size());word(p,hi.size());word(p,lx.size());word(p,mx.size());
    for (auto v:{&t,&lo,&hi,&lx,&mx,&lit}) p.insert(p.end(),v->begin(),v->end());
    assert(p.size()<n);
    Bytes w={'A','S','6','4'};
    word(w,n);word(w,p.size());
    w.insert(w.end(),p.begin(),p.end());
    word(w,0);word(w,0);
    return w;
}
void run() {
    // Successful empty output and rejection both return zero at the ABI.
    Bytes empty={'A','S','6','4',0,0,0,0};
    size_t written=999;
    assert(decode_frame(empty.data(),empty.size(),nullptr,0,written) && written==0);
    assert(!decode_frame(empty.data(),empty.size()-1,nullptr,0,written));
    for (unsigned iter=0;iter<500;++iter) {
        unsigned n=1+rng()%410;
        Bytes b(n);
        unsigned colors=1+rng()%13;
        for (unsigned i=0;i<n;++i) b[i]=rng()%colors;
        if (iter%3==0) {
            unsigned j=rng()%n;
            for (unsigned i=j;i<n;++i) b[i]=b[i-j];
        }
        roundtrip(b,6,true);
    }
    for (unsigned n:{6,7,8,18,19,20,255,256,257,260,261,262,263,273,274,275,300}) {
        Bytes b(n);
        for (auto& x:b) x=rng();
        Bytes a=b;
        a.insert(a.end(),b.begin(),b.end());
        roundtrip(a,6,true);
    }
    for (unsigned n:{0,1,7,11,12,16,63,64,65,255,256,257,65534,65535,65536,131071}) {
        Bytes b(n);
        for (auto& v:b) v=rng();
        for (int l:{1,3,6}) {
            roundtrip(b,l);
            roundtrip(Bytes(n,33),l);
        }
    }
    for (unsigned i=0;i<350;++i) {
        unsigned n;
        Bytes w=hand_made(63+i%203,n), plain;
        assert(reference(w,plain,n) && plain.size()==n);
        compare(w,n);
        compare(w,n-1);
        for (unsigned k=0;k<32;++k) {
            unsigned j=rng()%w.size();
            auto old=w[j];
            w[j]^=1<<(rng()%8);compare(w,n);
            w[j]=old;
        }
        w.resize(rng()%w.size());compare(w,n);
    }
    // Maximum command count, repeated D=1 with two tail literals.
    Bytes big={'A','S','6','4'};
    big.reserve(16+2*16383+7);
    word(big,65535);word(big,8+2*16383+3);word(big,16383);
    word(big,0);word(big,0);word(big,0);
    big.push_back(1);
    big.resize(16+2*16383,0);
    big.insert(big.end(),{65,66,67,0,0,0,0});
    Bytes maximum;
    assert(reference(big,maximum,65535) && maximum.size()==65535);
    assert(maximum[65532]==65 && maximum[65533]==66 && maximum[65534]==67);
    compare(big,65535);
    // Every one-byte substitution of the compressed overlap witness.
    Bytes witness={'A','S','6','4',16,0,11,0,1,0,0,0,0,0,0,0,89,0,65,0,0,0,0};
    for (auto& x:witness) {
        auto old=x;
        for (unsigned k=0;k<256;++k) { x=k;compare(witness,65535); }
        x=old;
    }
    printf("OK: %d scalar differential cases, %d round trips, %d independent size minima\n",
           comparisons,loops,optima);
}
}
int main() { test::run(); }

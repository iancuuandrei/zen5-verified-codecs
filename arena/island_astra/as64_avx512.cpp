// AS64 for Zen 5. Format and executable reference: competitors/astra_lean.
// Build in WSL using build.sh. Both ABI functions are single-threaded and reentrant.
#include "../../bench/referee/codec.h"
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <new>
#include <utility>


namespace {
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using std::min;
using std::max;
constexpr unsigned B = 65535, C = B / 4;
constexpr u32 magic = 0x34365341;
#define INLINE inline __attribute__((always_inline))
#define NOINLINE __attribute__((noinline))
template<class T> INLINE T get(const u8* s) {
    T x;
    __builtin_memcpy(&x, s, sizeof x);
    return x;
}
template<class T> INLINE void put(u8* p, T x) {
    __builtin_memcpy(p, &x, sizeof x);
}
INLINE __mmask64 mask(unsigned n) { return _bzhi_u64(~0ull, n); }
INLINE void move16(u8* dst, const u8* src) {
    _mm_storeu_si128((__m128i*)dst, _mm_loadu_si128((const __m128i*)src));
}
INLINE void move32(u8* dst, const u8* src) {
    _mm256_storeu_si256((__m256i*)dst, _mm256_loadu_si256((const __m256i*)src));
}
INLINE void move64(u8* dst, const u8* src) {
    _mm512_storeu_si512(dst, _mm512_loadu_si512(src));
}
INLINE void tail(u8* dst, const u8* src, unsigned count) {
    __mmask64 k = mask(count);
    _mm512_mask_storeu_epi8(dst, k, _mm512_maskz_loadu_epi8(k, src));
}
struct Tiles {
    alignas(64) u8 idx[64][64]{};
    u8 stride[64]{};
    constexpr Tiles() {
        for (unsigned d=1; d<64; ++d) {
            for (unsigned i=0; i<64; ++i) idx[d][i] = i % d;
            stride[d] = 64 - 64 % d;
        }
    }
};
constexpr Tiles tiles;
alignas(64) constexpr auto lanes = []{
    std::array<u8,64> a{};
    for (unsigned i=0; i<64; ++i) a[i]=i;
    return a;
}();

// Exact-size output even for a match ending at the page boundary.
INLINE void match_copy(u8* p, unsigned d, unsigned m) {
    const u8* src = p-d;
    if (d < 64 && d < m) {
        const auto seed = _mm512_maskz_loadu_epi8(mask(d), src);
        const auto tile = _mm512_permutexvar_epi8(_mm512_load_si512(tiles.idx[d]), seed);
        const unsigned step = tiles.stride[d];
        while (m > 64) {
            _mm512_storeu_si512(p, tile);
            p += step;
            m -= step;
        }
        _mm512_mask_storeu_epi8(p, mask(m), tile);
    } else {
        while (m > 64) {
            move64(p, src);
            p += 64;
            src += 64;
            m -= 64;
        }
        tail(p, src, m);
    }
}

struct Planes {
    const u8 *hi, *lx, *mx, *lit;
    const u8 *he, *xe, *ye, *end;
};
INLINE bool ext(const u8*& p, const u8* end, unsigned& len) {
    if (p==end) return false;
    unsigned ex=*p++;
    len+=ex;
    if (ex==255) {
        if (end-p<2) return false;
        len+=get<u16>(p);
        p+=2;
    }
    return true;
}

// The scalar path handles short batches, long escapes and exact tails.
NOINLINE bool checked(Planes& a, const u8* t, const u8* low, unsigned count,
                      u8* dst, unsigned& pos, unsigned n) {
    for (unsigned i=0; i<count; ++i) {
        unsigned b=t[i], l=b&7, m=4+((b>>3)&15), d=low[i]+1;
        if (b&128) {
            if (a.hi==a.he || !*a.hi) return false;
            d+=256 * *a.hi++;
        }
        if (l==7 && !ext(a.lx,a.xe,l)) return false;
        if (m==19 && !ext(a.mx,a.ye,m)) return false;
        if (l+m>n-pos || l>unsigned(a.end-a.lit) || d>pos+l) return false;
        if (l) {
            if (l<=64) tail(dst+pos,a.lit,l);
            else memcpy(dst+pos,a.lit,l);
            a.lit+=l;
            pos+=l;
        }
        match_copy(dst+pos,d,m);
        pos+=m;
    }
    return true;
}

template<int W> INLINE void wild(u8* p,const u8* s) {
    if constexpr(W==16) move16(p,s);
    if constexpr(W==32) move32(p,s);
    if constexpr(W==64) move64(p,s);
}
struct alignas(64) Batch {
    u16 out[96], lits[96], match[64], hist[64];
};

// 32-lane saturating prefix sums. A saturated output position always
// misses the fast-path guard. The checked fallback recomputes in u32.
template<unsigned Step> INLINE __m512i scan_step(__m512i x) {
    alignas(64) static constexpr auto perm=[]{
        std::array<u16,32> a{};
        for (unsigned i=Step;i<32;++i) a[i]=i-Step;
        return a;
    }();
    return _mm512_adds_epu16(x,_mm512_maskz_permutexvar_epi16(~0u<<Step,
                _mm512_load_si512(perm.data()),x));
}
INLINE __m512i scan(__m512i x) {
    return scan_step<16>(scan_step<8>(scan_step<4>(scan_step<2>(scan_step<1>(x)))));
}
struct Vec {
    __m512i a,b;
};
INLINE Vec widen(__m512i v) {
    return {_mm512_cvtepu8_epi16(_mm512_castsi512_si256(v)),
            _mm512_cvtepu8_epi16(_mm512_extracti64x4_epi64(v,1))};
}
INLINE Vec add(Vec a, Vec b) {
    return {_mm512_adds_epu16(a.a,b.a),_mm512_adds_epu16(a.b,b.b)};
}
INLINE Vec prefix(Vec v, unsigned carry) {
    auto x=scan(v.a), y=scan(v.b);
    x=_mm512_adds_epu16(x,_mm512_set1_epi16(carry));
    y=_mm512_adds_epu16(y,_mm512_permutexvar_epi16(_mm512_set1_epi16(31),x));
    return {x,y};
}
INLINE void save(u16* p,Vec v) {
    _mm512_store_si512(p,v.a); _mm512_store_si512(p+32,v.b);
}
INLINE unsigned last(Vec x) {
    return _mm_extract_epi16(_mm512_extracti32x4_epi32(x.b,3),7);
}
NOINLINE bool wide_lengths(Vec& ex, u64 bits, const u8*& p, const u8* end) {
    alignas(64) u8 ids[64];
    alignas(64) u16 words[64]={};
    _mm512_mask_compressstoreu_epi8(ids,bits,_mm512_load_si512(lanes.data()));
    for (unsigned k=0;k<unsigned(std::popcount(bits));++k) {
        unsigned v=0;
        if (!ext(p,end,v) || v>=65535) return false;
        words[ids[k]]=v;
    }
    ex={_mm512_load_si512(words),_mm512_load_si512(words+32)};
    return true;
}
INLINE bool lengths(Vec& v,__m512i small,u64 bits,const u8*& p,const u8* end) {
    unsigned c=std::popcount(bits);
    if (c>end-p) return false;
    auto bytes=_mm512_maskz_expandloadu_epi8(bits,p);
    Vec delta;
    if (_mm512_cmpeq_epi8_mask(bytes,_mm512_set1_epi8(-1))) [[unlikely]] {
        if (!wide_lengths(delta,bits,p,end)) return false;
    } else {
        delta=widen(bytes); p+=c;
    }
    v=add(widen(small),delta);
    return true;
}
template<int K> INLINE u32 build_half(Batch& b, __m512i out, __m512i ml,
                                    __m512i off, u32& bad) {
    // Compare the biased distance before subtracting one. In particular
    // 0xffff means distance 65,536 and can never refer into this block.
    auto start=_mm512_sub_epi16(out,ml);
    auto src=_mm512_sub_epi16(_mm512_add_epi16(start,_mm512_set1_epi16(-1)),off);
    bad|=_mm512_cmpge_epu16_mask(off,start);
    _mm512_store_si512(b.match+K,start);
    _mm512_store_si512(b.hist+K,src);
    return _mm512_cmplt_epu16_mask(off,_mm512_sub_epi16(ml,_mm512_set1_epi16(1)));
}
INLINE u64 longer(Vec v,int n) {
    u64 a = _mm512_cmpgt_epu16_mask(v.a,_mm512_set1_epi16(n));
    u64 b = _mm512_cmpgt_epu16_mask(v.b,_mm512_set1_epi16(n));
    return a | (b<<32);
}
NOINLINE void fixup(u8* p,const u8* lit,u8* out,unsigned d,unsigned m) {
    // replay() has already moved at least the first 16 literal bytes.
    unsigned l=p-out;
    if (l>16) {
        for (unsigned j=16;j<l;j+=32) move32(out+j,lit+j);
    }
    if (d>=64) {
        for(unsigned j=0;j<m;j+=64) move64(p+j,p+j-d);
    } else match_copy(p,d,m);
}
template<unsigned L, unsigned M>
NOINLINE void replay(const Batch& b,u8* dst,const u8* literals,u64 special) {
        for (size_t i=0;i<64;++i) {
            unsigned q=b.out[i+31],ls=b.lits[i+31],mp=b.match[i],hs=b.hist[i];
            wild<L>(dst+q,literals+ls);
            if ((special>>i)&1) [[unlikely]]
                fixup(dst+mp,literals+ls,dst+q,mp-hs,b.out[i+32]-mp);
            else wild<M>(dst+mp,dst+hs);
        }
}
NOINLINE bool body(const u8* s, unsigned p, u8* dst, unsigned n, const u8* inputEnd) {
    // Directory arithmetic is 32-bit. Establish all plane bounds before
    // forming pointers; even an invalid header cannot push them past s+p.
    if (p<8) return false;
    unsigned c=get<u16>(s), h=get<u16>(s+2), x=get<u16>(s+4), y=get<u16>(s+6);
    if (!c || 4*c>=n || h>c || x>3*c || y>3*c || 8+2*c+h+x+y>p) return false;
    const u8* t=s+8;
    const u8* low=t+c;
    const u8* high=low+c;
    Planes a{high, high+h, high+h+x, high+h+x+y, high+h, high+h+x, high+h+x+y, s+p};
    unsigned pos=0;
    for (; c>=64; c-=64, t+=64, low+=64) {
        auto tag=_mm512_loadu_si512(t);
        auto ll=_mm512_and_si512(tag,_mm512_set1_epi8(7));
        auto ml=_mm512_gf2p8affine_epi64_epi8(tag,_mm512_set1_epi64(0x0810204000000000ll),0);
        auto far=_mm512_movepi8_mask(tag);
        auto lx=_mm512_cmpeq_epi8_mask(ll,_mm512_set1_epi8(7));
        auto mx=_mm512_cmpeq_epi8_mask(ml,_mm512_set1_epi8(15));
        unsigned hc=std::popcount(far);
        if (hc>a.he-a.hi) return false;
        auto hi=_mm512_maskz_expandloadu_epi8(far,a.hi);
        if (_mm512_mask_cmpeq_epi8_mask(far,hi,_mm512_setzero_si512())) return false;
        auto lo=_mm512_loadu_si512(low);
        Vec off=widen(lo), H=widen(hi);
        off.a=_mm512_or_si512(off.a,_mm512_slli_epi16(H.a,8));
        off.b=_mm512_or_si512(off.b,_mm512_slli_epi16(H.b,8));
        Vec l,m;
        const u8 *xp=a.lx, *yp=a.mx;
        if (!lengths(l,ll,lx,xp,a.xe) ||
            !lengths(m,_mm512_add_epi8(ml,_mm512_set1_epi8(4)),mx,yp,a.ye)) return false;
        Vec out=prefix(add(l,m),pos);
        Vec lit=prefix(l,0);
        unsigned stop=last(out), count=last(lit);
        if (count>a.end-a.lit) return false;
        // Full-width literal loads may look into the following in-frame data,
        // never beyond the caller's input. Speculative bytes are overwritten
        // in command order. Stores stay within this block even on rejection.
        if (stop+64>n || count+32>inputEnd-a.lit) [[unlikely]] {
            if (!checked(a,t,low,64,dst,pos,n)) return false;
            continue;
        }
        Batch b;
        save(b.out+32,out); save(b.lits+32,lit);
        b.out[31]=pos; b.lits[31]=0;
        u32 bad=0;
        u64 sp0=build_half<0>(b,out.a,m.a,off.a,bad);
        u64 sp1=build_half<32>(b,out.b,m.b,off.b,bad);
        if (bad) return false;
        u64 overlap=sp0 | (sp1<<32);
        auto literals=a.lit;
        a.lit+=count; pos=stop; a.hi+=hc; a.lx=xp; a.mx=yp;
        // Adapt the two store widths to this group. Small groups of
        // exceptions cost less to repair than 64 extra-wide stores.
        auto l16=longer(l,16), m16=longer(m,16);
        auto m32=longer(m,32);
        if (std::popcount(m32)>10) {
            replay<32,64>(b,dst,literals,overlap|longer(l,32)|longer(m,64));
        } else if (std::popcount(l16)>2) {
            replay<32,32>(b,dst,literals,overlap|longer(l,32)|m32);
        } else if (std::popcount(m16)>3) {
            replay<16,32>(b,dst,literals,overlap|l16|m32);
        } else {
            replay<16,16>(b,dst,literals,overlap|l16|m16);
        }
    }
    if (c && !checked(a,t,low,c,dst,pos,n)) return false;
    if (a.hi!=a.he || a.lx!=a.xe || a.mx!=a.ye || a.end-a.lit!=n-pos) return false;
    memcpy(dst+pos,a.lit,n-pos);
    return true;
}
bool decode_frame(const u8* src, size_t n, u8* dst, size_t cap, size_t& written) {
    if (!src || n<8 || get<u32>(src)!=magic || (!dst && cap)) return false;
    const u8* end=src+n;
    src+=4;
    written=0;
    for (;;) {
        if (end-src<4) return false;
        unsigned size=get<u16>(src), p=get<u16>(src+2);
        src+=4;
        if (!size) return !p && src==end;
        if (size>cap-written || p>size || p>end-src) return false;
        if (size==p) memcpy(dst+written,src,size);
        else if (!body(src,p,dst+written,size,end)) return false;
        written+=size;
        src+=p;
    }
}
} // namespace

extern "C" size_t codec_decode(const u8* src, size_t n, u8* dst, size_t cap) {
    size_t written=0;
    return decode_frame(src,n,dst,cap,written) ? written : 0;
}

namespace {

// 65,535 bytes per block; a command spends at least four source bytes.
// The scratch planes are bounded even when the final choice is raw.
struct Writer {
    u8 tag[C], low[C], hi[C], lx[3*C], mx[3*C], lit[B+16];
    unsigned c,h,x,y,z,anchor;
    const u8* src;
    void reset(const u8* s) {
        c=h=x=y=z=anchor=0; src=s;
    }
    static INLINE void excess(u8* a, unsigned& j, unsigned v) {
        if (v>=255) {
            a[j++]=255;
            put<u16>(a+j, v-255);
            j+=2;
        } else a[j++]=v;
    }
    INLINE void emit(unsigned pos, unsigned len, unsigned dist) {
        unsigned l=pos-anchor, d=dist-1;
        tag[c]=min(l,7u) + 8*min(len-4,15u) + ((d>255)<<7);
        low[c++]=d;
        hi[h]=d>>8;
        h+=(d>255);
        if (l>=7) excess(lx,x,l-7);
        if (len>=19) excess(mx,y,len-19);
        if (l) {
            if (l<=16 && l+len>=16) move16(lit+z,src+anchor);
            else memcpy(lit+z,src+anchor,l);
            z+=l;
        }
        anchor=pos+len;
    }
    unsigned publish(u8* out, size_t cap, unsigned n) const {
        unsigned p=8+2*c+h+x+y+z+(n-anchor);
        if (min(p,n)>cap) return 0;
        if (p>=n) {
            memcpy(out,src,n);
            return n;
        }
        put<u16>(out,c); put<u16>(out+2,h);
        put<u16>(out+4,x); put<u16>(out+6,y);
        out+=8;
        memcpy(out,tag,c); out+=c;
        memcpy(out,low,c); out+=c;
        memcpy(out,hi,h); out+=h;
        memcpy(out,lx,x); out+=x;
        memcpy(out,mx,y); out+=y;
        memcpy(out,lit,z); out+=z;
        memcpy(out,src+anchor,n-anchor);
        return p;
    }
};
INLINE unsigned stretch(const u8* a, const u8* b, unsigned len) {
    unsigned i=0;
    while (i+8<=len) {
        u64 diff=get<u64>(a+i)^get<u64>(b+i);
        if (diff) return i+(std::countr_zero(diff)>>3);
        i+=8;
        if (i>=16) {
            while (i+64<=len) {
                u64 diff64=_mm512_cmpneq_epi8_mask(_mm512_loadu_si512(a+i),
                                                  _mm512_loadu_si512(b+i));
                if (diff64) return i+std::countr_zero(diff64);
                i+=64;
            }
        }
    }
    while (i<len && a[i]==b[i]) ++i;
    return i;
}
INLINE unsigned hash4(const u8* p) { return get<u32>(p)*2654435761u >> 16; }
template<unsigned K> INLINE unsigned hashk(const u8* p) {
    return ((get<u64>(p) << ((8-K)*8))*0x9E3779B185EBCA87ull) >> 49;
}

// Level 1. One most recent source per six-byte hash, with a rising
// stride across long literal runs and two insertions after a match.
struct Fast {
    u16 head[32768];
    template<unsigned K> void run(Writer& w,unsigned n) {
        const u8* s=w.src;
        memset(head,0,sizeof head);
        unsigned i=1, skip=0;
        while (i+8<=n) {
            unsigned h=hashk<K>(s+i), j=head[h];
            head[h]=i;
            if (((get<u64>(s+j)^get<u64>(s+i)) & ((1ull<<(8*K))-1))!=0) {
                i+=1+(skip++>>6);
                continue;
            }
            unsigned stop=i+K+stretch(s+i+K,s+j+K,n-i-K);
            unsigned d=i-j;
            while (i>w.anchor && i>d && s[i-1]==s[i-d-1]) --i;
            w.emit(i,stop-i,d);
            skip=0;
            i=stop;
            if (i+8<=n) {
                head[hashk<K>(s+i-2)]=i-2;
                head[hashk<K>(s+i-1)]=i-1;
            }
        }
    }
};

struct Match {
    unsigned len=0,dist=0;
    int score=0;
};
// Level 3. Every position enters the four-byte hash chain. Lazy search
// can postpone a match, extending back to the last output anchor.
struct Lazy {
    u16 head[65536], prev[B];
    const u8* s;
    unsigned n;
    INLINE void add(unsigned i) {
        unsigned h=hash4(s+i);
        prev[i]=head[h];
        head[h]=i;
    }
    template<unsigned Depth, unsigned Min>
    INLINE Match search(unsigned i) const {
        Match best;
        unsigned p=prev[i];
        for (unsigned tries=Depth; p!=B && tries; --tries,p=prev[p]) {
            if (get<u32>(s+p)!=get<u32>(s+i)) continue;
            if (best.len && s[p+best.len-1]!=s[i+best.len-1]) continue;
            unsigned d=i-p;
            unsigned l=4+stretch(s+i+4,s+p+4,n-i-4);
            if (l<Min) continue;
            int v=int(l)-2-(d>256)-(l>=19)-2*(l>=274);
            if (v>best.score || (v==best.score && best.dist<32 && d>=32)) {
                best={l,d,v};
                if (l>=96 || i+l==n) break;
            }
        }
        return best;
    }
    template<unsigned Depth, unsigned Min> void run(Writer& w,unsigned size) {
        s=w.src; n=size;
        memset(head,255,sizeof head);
        if (n<5) return;
        add(0);
        unsigned i=1;
        while (i+4<=n) {
            add(i);
            Match b=search<Depth,Min>(i);
            if (!b.len) { ++i; continue; }
            unsigned inserted=i+1;
            while (b.len<64 && i+5<=n) {
                add(i+1);
                inserted=i+2;
                Match next=search<Depth,Min>(i+1);
                if (next.score<=b.score) break;
                b=next;
                ++i;
            }
            unsigned end=i+b.len;
            while (i>w.anchor && i>b.dist && s[i-1]==s[i-b.dist-1]) --i;
            w.emit(i,end-i,b.dist);
            for (unsigned p=inserted; p<end && p+4<=n; ++p) add(p);
            i=end;
        }
    }
};

// Exact block Viterbi. The suffix-array index is built by counting-sort
// doubling. Deleting suffixes right to left leaves precisely the eligible
// earlier suffixes. The longest common prefix with either neighbour is
// the longest legal match; deletion merges the two edges by minimum LCP.
struct Suffixes {
    u16 sa[B], tmp[B], rank[2][B], left[B], right[B], lcp[B+1];
    unsigned count[B+1];
    u16 near_prev[B], heads[4096];
    void build(const u8* s, unsigned n) {
        u16* r=rank[0], *other=rank[1];
        memset(count,0,256*sizeof(unsigned));
        for (unsigned i=0;i<n;++i) ++count[s[i]];
        for (unsigned i=1;i<256;++i) count[i]+=count[i-1];
        for (unsigned i=n;i--;) sa[--count[s[i]]]=i;
        unsigned cls=0;
        for (unsigned k=0;k<n;++k) {
            if (!k || s[sa[k]]!=s[sa[k-1]]) ++cls;
            r[sa[k]]=cls;
        }
        for (unsigned step=1;cls<n;step*=2) {
            unsigned cnt=0;
            for (unsigned i=n-step;i<n;++i) tmp[cnt++]=i;
            for (unsigned k=0;k<n;++k) if (sa[k]>=step) tmp[cnt++]=sa[k]-step;
            memset(count,0,(cls+1)*sizeof(unsigned));
            for (unsigned i=0;i<n;++i) ++count[r[i]];
            for (unsigned j=1;j<=cls;++j) count[j]+=count[j-1];
            for (unsigned k=n;k--;) {
                unsigned i=tmp[k];
                sa[--count[r[i]]]=i;
            }
            cls=0;
            unsigned old=0, suffix=0;
            for (unsigned k=0;k<n;++k) {
                unsigned i=sa[k], h=r[i], t=i+step<n ? r[i+step] : 0;
                cls+=(h!=old || t!=suffix);
                other[i]=cls; old=h; suffix=t;
            }
            std::swap(r,other);
        }
        // Kasai's algorithm; B is an out-of-band linked-list sentinel.
        lcp[B]=0;
        memset(heads,255,sizeof heads);
        unsigned len=0;
        for (unsigned i=0;i<n;++i) {
            unsigned k=r[i]-1;
            unsigned j=k ? sa[k-1] : B;
            left[i]=j;
            right[i]=k+1<n ? sa[k+1] : B;
            if (j==B) len=0;
            else while (max(i,j)+len<n && s[i+len]==s[j+len]) ++len;
            lcp[i]=len;
            if (len) --len;
            if (i+4<=n) {
                unsigned h=hash4(s+i)>>4;
                near_prev[i]=heads[h];
                heads[h]=i;
            }
        }
    }

    INLINE std::pair<Match,Match> remove(const u8* s,unsigned i) {
        unsigned p=left[i], q=right[i];
        unsigned a=lcp[i], b=lcp[q];
        unsigned len=max(a,b);
        unsigned best=a>b ? p : b>a ? q : max(p,q);
        if (p!=B) right[p]=q;
        if (q!=B) { left[q]=p; lcp[q]=min(a,b); }
        Match near,far;
        if (len>=4) {
            if (i-best<=256) near={len,i-best};
            else {
                far={len,i-best};
                // A second price class, all D<=256. Enumerate every matching
                // four-byte prefix in this short window, including collisions.
                for (unsigned j=near_prev[i];j!=B && i-j<=256;j=near_prev[j]) {
                    if (get<u32>(s+i)!=get<u32>(s+j)) continue;
                    if (near.len && s[j+near.len]!=s[i+near.len]) continue;
                    unsigned k=4+stretch(s+i+4,s+j+4,len-4);
                    if (k>near.len) near={k,i-j};
                    if (k==len) { far={}; break; }
                }
            }
        }
        return {near,far};
    }
};

// Key order is (bytes, command count, negated endpoint). The secondary
// objectives never sacrifice a byte. A gap of at least four per command
// keeps its count below 2^16 and the offset in the low word is 0..65535.
constexpr u64 unit=1ull<<32, inf=1ull<<60;
INLINE unsigned endpoint(u64 key) { return B-u16(key); }
struct Minima {
    static constexpr unsigned shift=4, width=1<<shift, groups=(B+1)/width;
    u64 dp[B+1], levels[13][groups];
    // Insert at decreasing indices. Sparse table over complete groups;
    // only the two fringes of a long query need individual entries.
    void set(unsigned i, unsigned n, u64 key) {
        dp[i]=(key&~u64(B)) | (B-i);
        if (i%width || n-i<width-1) return;
        unsigned g=i>>shift;
        u64 b=dp[i];
        for (unsigned k=1;k<width;++k) b=min(b,dp[i+k]);
        levels[0][g]=b;
        for (unsigned k=1; (width<<k)<=n-i+1; ++k)
            levels[k][g]=min(levels[k-1][g],levels[k-1][g+(1u<<(k-1))]);
    }
    INLINE u64 range(unsigned i, unsigned j) const {
        u64 v=dp[i];
        if (j-i>=2*width) {
            unsigned lo=(i+width-1)>>shift, hi=(j+1)>>shift;
            unsigned k=std::bit_width(hi-lo)-1;
            v=min(levels[k][lo],levels[k][hi-(1u<<k)]);
            for (;i<lo*width;++i) v=min(v,dp[i]);
            i=hi*width;
        }
        for (;i<=j;++i) v=min(v,dp[i]);
        return v;
    }
};
struct Optimal {
    Suffixes index;
    Minima rmq;
    u64 match[B+1];
    u16 queue[B+1], start[B+1], length[B+1], dist[B+1];
    INLINE u64 edge(unsigned i, unsigned len) const {
        u64 v=rmq.range(i+4,i+min(len,18u));
        if (len>=19) v=min(v,unit+rmq.range(i+19,i+min(len,273u)));
        if (len>=274) v=min(v,3*unit+rmq.range(i+274,i+len));
        return v;
    }
    void run(Writer& w,unsigned n) {
        const u8* s=w.src;
        index.build(s,n);
        rmq.set(n,n,0);
        unsigned first=0,last=0;
        u64 long_gap=inf;
        for (unsigned i=n;i--;) {
            auto [near,far]=index.remove(s,i);
            u64 best=inf;
            Match chosen;
            if (near.len) { best=2*unit+edge(i,near.len); chosen=near; }
            if (far.len) {
                u64 v=3*unit+edge(i,far.len);
                if (v<best) { best=v; chosen=far; }
            }
            if (chosen.len) {
                length[i]=endpoint(best)-i; dist[i]=chosen.dist;
                match[i]=(best&~u64(B))+unit*i+(1ull<<16)+(B-i);
            } else match[i]=inf;
            // Minimize j-i + excess(j-i) + price of a match at j.
            // Tail literals have no extension. Keep a monotone deque for
            // 7..261 and a running minimum for 262..end.
            if (i+262<n) long_gap=min(long_gap,match[i+262]);
            if (first<last && queue[first]>i+261) ++first;
            if (i+7<n) {
                unsigned j=i+7;
                while (first<last && match[queue[last-1]]>=match[j]) --last;
                queue[last++]=j;
            }
            u64 v=min(unit*n+(B-n),long_gap+3*unit);
            if (first<last) v=min(v,unit+match[queue[first]]);
            for (unsigned j=i;j<min(i+7,n);++j) v=min(v,match[j]);
            start[i]=endpoint(v);
            rmq.set(i,n,v-i*unit);
        }
        while (w.anchor<n) {
            unsigned j=start[w.anchor];
            if (j==n) break;
            w.emit(j,length[j],dist[j]);
        }
    }
};
NOINLINE size_t encode(const u8* src, size_t n, u8* dst, size_t cap, int level) {
    if (!dst || (n && !src) || cap<8) return 0;
    put<u32>(dst,magic);
    if (!n) { put<u32>(dst+4,0); return 8; }
    std::unique_ptr<Writer> w(new(std::nothrow) Writer);
    if (!w) return 0;
    std::unique_ptr<Fast> fast;
    std::unique_ptr<Lazy> lazy;
    std::unique_ptr<Optimal> opt;
    if (level>=6) opt.reset(new(std::nothrow) Optimal);
    else if (level>=3) lazy.reset(new(std::nothrow) Lazy);
    else fast.reset(new(std::nothrow) Fast);
    if (!fast && !lazy && !opt) return 0;
    size_t used=4;
    while (n) {
        if (cap-used<8) return 0;
        unsigned size=min<size_t>(B,n);
        w->reset(src);
        if (size>11) {
            if (fast) fast->run<6>(*w,size);
            else if (lazy) lazy->run<64,5>(*w,size);
            else opt->run(*w,size);
        }
        unsigned p=w->publish(dst+used+4,cap-used-8,size);
        if (!p) return 0;
        put<u16>(dst+used,size);
        put<u16>(dst+used+2,p);
        used+=4+p; src+=size; n-=size;
    }
    put<u32>(dst+used,0);
    return used+4;
}
} // namespace

extern "C" size_t codec_encode(const u8* src, size_t n, u8* dst, size_t cap, int level) {
    // Referee v1 reports decode durations only. Opt in to one stderr row per encode.
    if (!std::getenv("AS64_TIME_ENCODE")) return encode(src,n,dst,cap,level);
    using clock=std::chrono::steady_clock;
    auto start=clock::now();
    size_t bytes=encode(src,n,dst,cap,level);
    auto ns=std::chrono::duration_cast<std::chrono::nanoseconds>(clock::now()-start).count();
    std::fprintf(stderr,"AS64_ENCODE %d %zu %zu %lld\n",level,n,bytes,(long long)ns);
    return bytes;
}

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iterator>
#include <vector>
using namespace std;
using u8 = unsigned char;
unsigned word(const u8* s) { return s[0]+256*s[1]; }
unsigned ext(const u8*& p) { unsigned e=*p++; if(e==255){e+=word(p); p+=2;}return e;}
struct Stats {
    uint64_t n=0,c=0,longb=0,ev[16]{},tail=0;
    void file(const char* path) {
        ifstream f(path,ios::binary);
        vector<u8> a(istreambuf_iterator<char>{f},{});
        const u8* s=a.data()+4;
        while (word(s)) {
            unsigned size=word(s), p=word(s+2);
            s+=4;
            if (size>p) {
                unsigned k=word(s),h=word(s+2),x=word(s+4),y=word(s+6);
                auto t=s+8, lo=t+k, hi=lo+k, lx=hi+h, mx=lx+x;
                n+=size; c+=k; tail+=k%64;
                bool b=false;
                for(unsigned i=0;i<k;++i) {
                    unsigned l=t[i]&7, m=4+((t[i]>>3)&15), d=lo[i]+1;
                    if (l==7) l+=ext(lx);
                    if (m==19) m+=ext(mx);
                    if (t[i]&128) d+=256 * *hi++;
                    bool e[]={l==0,l>8,l>16,l>32,m>16,m>32,m>64,d<16,d<32,d<std::min(m,32u),l>16||m>32||d<m,l>32||m>64||d<m,d<64&&d<m,m>255||l>255,d<=l,d<l+32};
                    for(int j=0;j<16;++j) ev[j]+=e[j];
                    b|=l>255||m>255;
                    if(i%64==63){longb+=64*b;b=false;}
                }
            }
            s+=p;
        }
    }
    void show(const char* name) {
        printf("%9s %5.2f %5.1f %5.1f ",name,n/double(c),100.*longb/c,100.*tail/c);
        for(auto v:ev) printf("%5.1f ",100.*v/c);
        printf("\n");
    }
};
int main(int argc,char** argv) {
    Stats t;
    puts("      file B/cmd  long  tail    l0   l>8  l>16  l>32  m>16  m>32  m>64   d16   d32  ov32  sp32  sp64  ov64 large  in_l  near");
    for(int i=1;i<argc;++i) {
        Stats s;s.file(argv[i]);s.show(argv[i]);t.file(argv[i]);
    }
    t.show("ALL");
}

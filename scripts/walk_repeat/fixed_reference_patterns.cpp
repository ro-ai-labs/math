// Exact overlapping word, run and lag statistics for a packed MSB-first bit walk.
// Usage: fixed_reference_patterns FILE NUMBER_OF_BITS [MAX_WORD_BITS: 8|16|24]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fcntl.h>
#include <iostream>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>
using namespace std;

static string binary(uint32_t x, unsigned width) {
    string s(width, '0');
    for (unsigned j = 0; j < width; ++j) if (x & (1u << j)) s[width-j-1] = '1';
    return s;
}
static uint64_t bits64(const uint8_t* p, uint64_t offset) {
    uint64_t word; memcpy(&word,p+(offset >> 3),8); word=__builtin_bswap64(word);
    unsigned shift=offset & 7;
    return shift ? (word << shift) | (uint64_t(p[(offset >> 3)+8]) >> (8-shift)) : word;
}
int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) { cerr << "usage: analyze FILE NBITS [8|16|24]\n"; return 2; }
    uint64_t n;
    try { n=stoull(argv[2]); } catch (...) { cerr << "invalid bit count\n"; return 2; }
    unsigned maxword=argc==4 ? unsigned(stoul(argv[3])) : 24;
    if (!n || (maxword!=8 && maxword!=16 && maxword!=24)) { cerr << "invalid arguments\n"; return 2; }
    int fd=open(argv[1],O_RDONLY); struct stat st{};
    if (fd<0 || fstat(fd,&st) || uint64_t(st.st_size)<(n+7)/8) { cerr << "input missing or truncated\n"; return 2; }
    auto p=(const uint8_t*)mmap(nullptr,(n+7)/8,PROT_READ,MAP_PRIVATE,fd,0);
    if (p==MAP_FAILED) { cerr << "mmap failed\n"; return 2; }
    vector<uint64_t> c8(1u<<8), c16(maxword>=16 ? (1u<<16):0), c24(maxword>=24 ? (1u<<24):0);
    uint64_t ones=0, runcount[2]={}, maxrun[2]={}, maxstart[2]={}, run=0;
    array<array<uint64_t,129>,2> runhist{};
    int last=-1; uint32_t word=0;
    auto finishrun=[&](uint64_t pos) {
        if (last<0) return;
        ++runcount[last]; ++runhist[last][min<uint64_t>(run,128)];
        if (run>maxrun[last]) { maxrun[last]=run; maxstart[last]=pos-run; }
    };
    for(uint64_t i=0;i<n;++i) {
        unsigned b=(p[i>>3]>>(7-(i&7)))&1; ones+=b; word=((word<<1)|b)&0xffffff;
        if (i>=7) ++c8[word&255];
        if (maxword>=16 && i>=15) ++c16[word&65535];
        if (maxword>=24 && i>=23) ++c24[word];
        if (int(b)!=last) { finishrun(i); last=b; run=1; } else ++run;
    }
    finishrun(n);
    cout << "{\"nbits\":" << n << ",\"ones\":" << ones << ",\"runs\":{";
    for(int b=0;b<2;++b) {
        if(b) cout << ',';
        cout << '"' << b << "\":{\"count\":" << runcount[b] << ",\"maximum\":" << maxrun[b] << ",\"maximum_offset\":" << maxstart[b] << ",\"histogram\":{";
        bool first=true; for(int j=1;j<=128;++j) if(runhist[b][j]) { if(!first) cout << ','; first=false; cout << '"' << j << "\":" << runhist[b][j]; }
        cout << "}}";
    }
    cout << "},\"lags\":{";
    const vector<unsigned> lags={1,2,3,4,8,16,32,64,128,256,512,1024,4096,65536};
    bool first=true;
    for(unsigned lag:lags) if(lag<n) {
        uint64_t i=0, mismatch=0, lim=n-lag;
        for(;i+64<=lim;i+=64) mismatch+=__builtin_popcountll(bits64(p,i)^bits64(p,i+lag));
        for(;i<lim;++i) mismatch+=((p[i>>3]>>(7-(i&7)))^(p[(i+lag)>>3]>>(7-((i+lag)&7))))&1;
        if(!first) cout << ','; first=false;
        cout << '"' << lag << "\":{\"pairs\":" << lim << ",\"mismatches\":" << mismatch << '}';
    }
    cout << "},\"words\":{";
    first=true;
    auto emit=[&](int width, const vector<uint64_t>& counts) {
        if(!first) cout << ','; first=false;
        cout << '"' << width << "\":{\"windows\":" << (n>=uint64_t(width)?n-width+1:0) << ",\"top\":[";
        vector<pair<uint64_t,uint32_t>> top; top.reserve(21);
        for(uint32_t j=0;j<counts.size();++j) if(counts[j]) {
            pair<uint64_t,uint32_t> x={counts[j],j};
            if(top.size()<20) {top.push_back(x); if(top.size()==20) sort(top.begin(),top.end(),greater<>());}
            else if(x>top.back()) {top.back()=x; sort(top.begin(),top.end(),greater<>());}
        }
        sort(top.begin(),top.end(),greater<>());
        for(size_t j=0;j<top.size();++j) { if(j)cout<<','; cout << "{\"pattern\":\"" << binary(top[j].second,width) << "\",\"count\":" << top[j].first << '}'; }
        cout << ']';
        if(width==8) { cout << ",\"counts\":{"; for(unsigned j=0;j<256;++j) { if(j)cout<<','; cout << '"' << binary(j,8) << "\":" << counts[j]; } cout << '}'; }
        cout << '}';
    };
    emit(8,c8); if(maxword>=16)emit(16,c16); if(maxword>=24)emit(24,c24);
    cout << "}}\n";
    munmap((void*)p,(n+7)/8); close(fd);
}

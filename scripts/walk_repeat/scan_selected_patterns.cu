// Exact single-pass dictionary scan for selected 32, 48, or 64–70 bit binary patterns.
// A GPU 64-bit prefix table retains collision chains; the remaining suffix
// bits are checked by GPU and independently verified on CPU. Inputs are
// packed MSB-first with separate component boundaries; each bit start is
// scanned exactly once in nonoverlapping primary chunks plus read-only halo.
#include <cuda_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std; using u32=uint32_t;using u64=uint64_t;
static constexpr u32 EMPTY=0xffffffffu;
static constexpr u32 BLOOM_BITS=1u<<24;
#ifndef SCAN_CHUNK_BYTES
#define SCAN_CHUNK_BYTES (64u<<20)
#endif
static constexpr size_t CHUNK=SCAN_CHUNK_BYTES;
static constexpr u32 OUT_CAP=1u<<20;
struct Pat {u64 prefix; u32 suffix; u32 len;};
struct Slot {u64 key;u32 head;u32 padding;};
struct Hit {u32 pat;u32 bit;};
void chk(cudaError_t x){if(x!=cudaSuccess)throw runtime_error(cudaGetErrorString(x));}
__host__ __device__ __forceinline__ u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
__device__ __forceinline__ u64 load64(const unsigned char* p){u64 r=0;
 #pragma unroll
 for(int j=0;j<8;j++)r=(r<<8)|p[j];return r;}
__global__ void scan(const unsigned char* bits,u64 nbits,u32 primary_bytes,int anchorbits,const Slot* slots,u32 mask,const u32* links,const Pat* patterns,const u32* bloom,Hit* out,unsigned long long* count){
 for(u32 byte=blockIdx.x*blockDim.x+threadIdx.x;byte<primary_bytes;byte+=gridDim.x*blockDim.x){
  u64 pos=u64(byte)*8;if(pos+anchorbits>nbits)continue;
  u64 word=load64(bits+byte);unsigned x=bits[byte+8], y=bits[byte+9];
  #pragma unroll
  for(int off=0;off<8;off++){
   if(pos+off+anchorbits>nbits)break;
   u64 key64=off?((word<<off)|(u64(x)>>(8-off))):word;
   u64 key=key64>>(64-anchorbits);
   u32 b=key>>(anchorbits-24);if(!(bloom[b>>5]&(1u<<(b&31))))continue;
   u32 at=mix(key)&mask;while(slots[at].head!=EMPTY&&slots[at].key!=key)at=(at+1)&mask;
   if(slots[at].head==EMPTY)continue;
   for(u32 k=slots[at].head;k!=EMPTY;k=links[k]){
    Pat p=patterns[k];if(pos+off+p.len>nbits)continue;
    int tail=p.len-anchorbits;u32 v=tail?(((x<<8)|y)>>(16-off-tail))&((1u<<tail)-1):0;
    if(v!=p.suffix)continue;
    unsigned long long idx=atomicAdd(count,1ULL);if(idx<OUT_CAP)out[idx]={k,u32(pos+off)};
   }
  }
 }
}
vector<string> split(const string& s){vector<string> out;size_t p=0;while(true){size_t q=s.find('\t',p);out.push_back(s.substr(p,q==string::npos?q:q-p));if(q==string::npos)break;p=q+1;}return out;}
bool cpu_equal(const vector<unsigned char>& b,u64 offset,const string& pattern){for(size_t j=0;j<pattern.size();j++)if(((b[(offset+j)>>3]>>(7-((offset+j)&7)))&1)!=(pattern[j]-'0'))return false;return true;}
int main(int argc,char**argv){try{
 if(argc!=4){cerr<<"usage: scan_selected_patterns DICTIONARY.tsv COMPONENTS.tsv OUTPUT.tsv\n";return 2;}
 ifstream dict(argv[1]);if(!dict)throw runtime_error("open dictionary failed");string line;vector<string> words;vector<Pat> pats;
 int anchorbits=0;
 while(getline(dict,line)){if(!line.empty()&&line.back()=='\r')line.pop_back();if(line.empty())continue;auto v=split(line);if(v.size()!=2||v[0]!=to_string(words.size()))throw runtime_error("dictionary rows must be sequential ID and bit string");string s=v[1];if(!(((s.size()==32||s.size()==48))||(s.size()>=64&&s.size()<=70))||s.find_first_not_of("01")!=string::npos)throw runtime_error("pattern must be 32, 48, or 64-70 binary bits");int anchor=s.size()<64?s.size():64;if(anchorbits==0)anchorbits=anchor;if(anchorbits!=anchor)throw runtime_error("dictionary must use same anchor length");u64 x=0;for(int i=0;i<anchorbits;i++)x=(x<<1)|(s[i]-'0');u32 y=0;for(size_t i=anchorbits;i<s.size();i++)y=(y<<1)|(s[i]-'0');words.push_back(s);pats.push_back({x,y,u32(s.size())});}
 if(words.empty())throw runtime_error("empty dictionary");u32 size=1;while(size<pats.size()*4)size<<=1;u32 mask=size-1;vector<Slot> slots(size);for(auto& x:slots)x={0,EMPTY,0};vector<u32> links(pats.size(),EMPTY),bloom(BLOOM_BITS/32);
 for(u32 i=0;i<pats.size();i++){u64 key=pats[i].prefix;u32 at=mix(key)&mask;while(slots[at].head!=EMPTY&&slots[at].key!=key)at=(at+1)&mask;slots[at].key=key;links[i]=slots[at].head;slots[at].head=i;u32 q=key>>(anchorbits-24);bloom[q>>5]|=1u<<(q&31);}
 Slot*dslots;u32*dlinks,*dbloom;Pat*dpats;Hit*dout;unsigned char*data;unsigned long long*counter;
 chk(cudaMalloc(&dslots,slots.size()*sizeof(Slot)));chk(cudaMemcpy(dslots,slots.data(),slots.size()*sizeof(Slot),cudaMemcpyHostToDevice));
 chk(cudaMalloc(&dlinks,links.size()*sizeof(u32)));chk(cudaMemcpy(dlinks,links.data(),links.size()*sizeof(u32),cudaMemcpyHostToDevice));
 chk(cudaMalloc(&dbloom,bloom.size()*sizeof(u32)));chk(cudaMemcpy(dbloom,bloom.data(),bloom.size()*sizeof(u32),cudaMemcpyHostToDevice));
 chk(cudaMalloc(&dpats,pats.size()*sizeof(Pat)));chk(cudaMemcpy(dpats,pats.data(),pats.size()*sizeof(Pat),cudaMemcpyHostToDevice));
 chk(cudaMalloc(&dout,size_t(OUT_CAP)*sizeof(Hit)));chk(cudaMalloc(&counter,sizeof(unsigned long long)));chk(cudaMalloc(&data,CHUNK+16));
 vector<unsigned char> host(CHUNK+16);vector<Hit> hits(OUT_CAP);
 ifstream mf(argv[2]);if(!mf)throw runtime_error("cannot open manifest");if(!getline(mf,line))throw runtime_error("empty manifest");if(!line.empty()&&line.back()=='\r')line.pop_back();auto header=split(line);vector<string> expected={"walk_id","component_id","path","bit_offset","bit_length","start_scalar_hex"};if(header!=expected)throw runtime_error("invalid manifest header");
 ofstream out(argv[3]);if(!out)throw runtime_error("cannot open output");out<<"pattern_id\tcomponent_id\tbit_offset\n";u64 totalbits=0,totalhits=0;int components=0;
 while(getline(mf,line)){if(!line.empty()&&line.back()=='\r')line.pop_back();if(line.empty())continue;auto a=split(line);if(a.size()!=6||a[3]!="0")throw runtime_error("need 6-column manifest and zero bit_offset");u64 nbits=stoull(a[4]);ifstream in(a[2],ios::binary|ios::ate);if(!in)throw runtime_error("cannot open component: "+a[2]);u64 filebytes=in.tellg();if(filebytes<(nbits+7)/8)throw runtime_error("short component");u64 bytes=(nbits+7)/8;
  for(u64 start=0;start<bytes;start+=CHUNK){size_t primary=min<u64>(CHUNK,bytes-start);size_t avail=min<u64>(primary+9,bytes-start);memset(host.data(),0,primary+16);in.seekg(start);if(!in.read((char*)host.data(),avail))throw runtime_error("short chunk");chk(cudaMemcpy(data,host.data(),primary+16,cudaMemcpyHostToDevice));chk(cudaMemset(counter,0,sizeof(unsigned long long)));
   scan<<<8192,256>>>(data,nbits-start*8,primary,anchorbits,dslots,mask,dlinks,dpats,dbloom,dout,counter);chk(cudaGetLastError());unsigned long long count;chk(cudaMemcpy(&count,counter,sizeof(count),cudaMemcpyDeviceToHost));if(count>OUT_CAP)throw runtime_error("hit overflow; reduce chunk size");
   if(count){chk(cudaMemcpy(hits.data(),dout,count*sizeof(Hit),cudaMemcpyDeviceToHost));for(size_t i=0;i<count;i++){auto h=hits[i];if(h.pat>=words.size()||h.bit>=primary*8||!cpu_equal(host,h.bit,words[h.pat]))throw runtime_error("GPU hit verification failed");out<<h.pat<<'\t'<<a[1]<<'\t'<<start*8+h.bit<<'\n';}totalhits+=count;}
  }totalbits+=nbits;++components;cerr<<"completed "<<a[1]<<" bits "<<nbits<<" total_hits "<<totalhits<<"\n";
 }
 out.close();if(!out)throw runtime_error("output failure");cerr<<"COMPLETE components "<<components<<" bits "<<totalbits<<" matches "<<totalhits<<"\n";return 0;
 }catch(const exception&x){cerr<<"error: "<<x.what()<<'\n';return 1;}}

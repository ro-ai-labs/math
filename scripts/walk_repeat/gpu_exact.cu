#include <cuda_runtime.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using u32=uint32_t;using u64=uint64_t;
constexpr u32 EMPTY=0xffffffffu;
constexpr int MAX_OUT=1<<20;
struct Segment {string path;u64 byte_offset,bits;int seed;};
struct Group {u32 base[5];int seed[4];u64 pos[4];};
struct Candidate {u32 anchor;u32 query;};
void chk(cudaError_t v){if(v!=cudaSuccess)throw runtime_error(cudaGetErrorString(v));}
__device__ __forceinline__ u64 load64(const unsigned char* p){
 u64 x=0;
 #pragma unroll
 for(int i=0;i<8;i++)x=(x<<8)|p[i];
 return x;
}
__device__ __forceinline__ u64 hash64(u64 x){
 x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
__global__ void insert(const unsigned char* bits,u32 num,u32 base,u64* keys,u32* heads,u32* links,u32 mask,u32* bloom,u32* zerohead){
 for(u32 j=blockIdx.x*blockDim.x+threadIdx.x;j<num;j+=gridDim.x*blockDim.x){
  u64 key=load64(bits+j);u32 idx=base+j;u32 high=key>>32;
  atomicOr(bloom+(high>>5),1u<<(high&31));
  if(!key){links[idx]=atomicExch(zerohead,idx);continue;}
  u32 at=hash64(key)&mask;
  while(true){
   u64 old=atomicCAS((unsigned long long*)(keys+at),0ULL,(unsigned long long)key);
   if(old==0||old==key){links[idx]=atomicExch(heads+at,idx);break;}
   at=(at+1)&mask;
  }
 }
}
__global__ void query(const unsigned char* bits,u64 nbits,u32 startbyte,u32 endbyte,const u64* keys,const u32* heads,const u32* links,u32 mask,const u32* bloom,u32 zerohead,Group group,int queryseed,u64 querypos,Candidate* output,unsigned long long* count){
 for(u32 byte=startbyte+blockIdx.x*blockDim.x+threadIdx.x;byte<endbyte;byte+=gridDim.x*blockDim.x){
  u64 p=u64(byte)*8;if(p+64>nbits)continue;
  u64 word=load64(bits+byte);
  unsigned next=bits[byte+8];
  #pragma unroll
  for(int off=0;off<8;off++){
   if(p+off+64>nbits)break;
   u64 key=off?((word<<off)|(u64(next)>>(8-off))):word;
   u32 high=key>>32;
   if(!(bloom[high>>5]&(1u<<(high&31))))continue;
   u32 head;
   if(!key)head=zerohead;
   else{
    u32 at=hash64(key)&mask;
    while(keys[at]&&keys[at]!=key)at=(at+1)&mask;
    if(!keys[at])continue;
    head=heads[at];
   }
   for(u32 h=head;h!=EMPTY;h=links[h]){
    int which=(h>=group.base[1])+(h>=group.base[2])+(h>=group.base[3]);
    if(group.seed[which]==queryseed && group.pos[which]+u64(h-group.base[which])*8==querypos+p+off)continue;
    unsigned long long ix=atomicAdd(count,1ULL);
    if(ix<MAX_OUT){output[ix].anchor=h;output[ix].query=u32(p+off);}
   }
  }
 }
}
vector<unsigned char> read_file(const Segment& s){
 vector<unsigned char> data((s.bits+7)/8+8);
 ifstream f(s.path,ios::binary);if(!f)throw runtime_error("cannot open "+s.path);
 f.seekg(s.byte_offset);if(!f.read((char*)data.data(),data.size()-8))throw runtime_error("short read "+s.path);
 return data;
}
int main(int argc,char**argv){
 if(argc<4){cerr<<"usage: matcher FIRST_BATCH END_BATCH QUERY_LIMIT [manifest] [QUERY_START]\n";return 2;}
 int first=stoi(argv[1]),last=stoi(argv[2]),qlimit=stoi(argv[3]);string manifest=argc>4?argv[4]:"files.txt";
 ifstream ff(manifest);vector<Segment> all;Segment s;while(ff>>s.path>>s.byte_offset>>s.bits>>s.seed)all.push_back(s);
 if(all.empty()||first<0||last<=first||last>(int(all.size())+3)/4)return 2;
 qlimit=min(qlimit,int(all.size()));int qstart=argc>5?stoi(argv[5]):0;if(qstart<0||qstart>qlimit)return 2;u32 mask=(1u<<30)-1;
 u64* keys;u32 *heads,*links,*bloom,*zerohead;unsigned long long *counter;Candidate*out;unsigned char* device;
 chk(cudaMalloc(&keys,(u64(mask)+1)*8));chk(cudaMalloc(&heads,(u64(mask)+1)*4));
 chk(cudaMalloc(&links,500000000ULL*4));chk(cudaMalloc(&bloom,(1ULL<<32)/8));
 chk(cudaMalloc(&zerohead,4));chk(cudaMalloc(&counter,8));chk(cudaMalloc(&out,MAX_OUT*sizeof(Candidate)));
 chk(cudaMalloc(&device,125000032));vector<Candidate> host(MAX_OUT);
 for(int batch=first;batch<last;batch++){
  auto t=chrono::steady_clock::now();int begin=batch*4,end=min(begin+4,int(all.size()));Group g{};
  u32 size=0;for(int i=0;i<4;i++){g.base[i]=size;g.seed[i]=i<end-begin?all[begin+i].seed:-1;g.pos[i]=i<end-begin?all[begin+i].byte_offset*8:0;if(i<end-begin){auto& a=all[begin+i];if(a.bits>1000000000)throw runtime_error("segment too long");size+=a.bits<64?0:(a.bits-64)/8+1;}}g.base[4]=size;
  if(size>500000000)throw runtime_error("too many anchors");
  chk(cudaMemset(keys,0,(u64(mask)+1)*8));chk(cudaMemset(heads,255,(u64(mask)+1)*4));
  chk(cudaMemset(bloom,0,(1ULL<<32)/8));chk(cudaMemset(zerohead,255,4));
  for(int i=begin;i<end;i++){
   auto data=read_file(all[i]);chk(cudaMemcpy(device,data.data(),data.size(),cudaMemcpyHostToDevice));
   u32 num=g.base[i-begin+1]-g.base[i-begin];
   if(num)insert<<<8192,256>>>(device,num,g.base[i-begin],keys,heads,links,mask,bloom,zerohead);
   chk(cudaGetLastError());chk(cudaDeviceSynchronize());
  }
  u32 zh;chk(cudaMemcpy(&zh,zerohead,4,cudaMemcpyDeviceToHost));
  string temp="batch"+to_string(batch)+".tmp",dest="batch"+to_string(batch)+".tsv";
  ofstream output(temp);if(!output)throw runtime_error("cannot create output");
  output<<"anchor_file\tanchor_offset\tquery_file\tquery_offset\n";
  for(int j=max(begin,qstart);j<qlimit;j++){
   auto data=read_file(all[j]);chk(cudaMemcpy(device,data.data(),data.size(),cudaMemcpyHostToDevice));
   u32 bytes=(all[j].bits+7)/8;
   for(u32 off=0;off<bytes;off+=1<<22){
    u32 bound=min<uint64_t>(bytes,u64(off)+(1<<22));chk(cudaMemset(counter,0,8));
    query<<<8192,256>>>(device,all[j].bits,off,bound,keys,heads,links,mask,bloom,zh,g,all[j].seed,all[j].byte_offset*8,out,counter);
    chk(cudaGetLastError());unsigned long long count;chk(cudaMemcpy(&count,counter,8,cudaMemcpyDeviceToHost));
    if(count>MAX_OUT)throw runtime_error("candidate overflow; rerun with smaller query chunk");
    if(count){chk(cudaMemcpy(host.data(),out,size_t(count)*sizeof(Candidate),cudaMemcpyDeviceToHost));
     for(u32 k=0;k<count;k++){auto v=host[k];int which=(v.anchor>=g.base[1])+(v.anchor>=g.base[2])+(v.anchor>=g.base[3]);
       output<<begin+which<<"\t"<<u64(v.anchor-g.base[which])*8<<"\t"<<j<<"\t"<<v.query<<"\n";
     }
    }
   }
  }
  output.close();if(!output)throw runtime_error("write error");if(rename(temp.c_str(),dest.c_str()))throw runtime_error("cannot commit batch output");
  cerr<<"batch "<<batch<<" anchors "<<size<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
}

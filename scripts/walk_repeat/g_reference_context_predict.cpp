// Fixed 10-billion-bit, MSB-first G-threshold comparison experiment.
// Build: g++ -O3 -march=native -pthread -std=c++17 g_reference_context_predict.cpp -o /tmp/g-context
// Run: /tmp/g-context INPUT.bits THREADS > result.csv
// Train on first 7 billion bits, skip 1 billion, test on final 2 billion.
// Split both ranges into 100-million-bit blocks, resetting contexts at each
// boundary and excluding the first 20 bits. For m=1,2,4,8,12,16,20, train
// majority predictors (ties -> one). For m<=12, also learn Jeffreys-smoothed
// probabilities, then output held-out log-likelihood gain over the training
// marginal probability in nats. A positive gain favors the context model.
// MODEL reports the number of contexts that predict zero; BLOCK reports the
// number tested, ones, then (correct, predicted-zero, correct-zero) per m.
// SCORE reports aggregate log-likelihood gains for each length <=12 per block.
#include <array>
#include <cmath>
#include <atomic>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <thread>
#include <unistd.h>
#include <vector>
using U=uint32_t;
constexpr int K=20, J=7;
constexpr uint64_t BLOCK=100000000;
constexpr uint64_t N=10000000000ULL;
constexpr U MASK=(1U<<K)-1;
const int ms[J]={1,2,4,8,12,16,20};
struct Out {uint64_t total=0,ones=0; std::array<uint64_t,J> correct{}, predicted_zero{}, zero_correct{};};
int main(int argc,char**argv){
 if(argc!=3){fprintf(stderr,"usage: %s file threads\n",argv[0]); return 1;}
 int fd=open(argv[1],O_RDONLY); struct stat st; if(fd<0||fstat(fd,&st)||st.st_size!=N/8){perror("input");return 2;} const auto *data=(const uint8_t*)mmap(nullptr,N/8,PROT_READ,MAP_PRIVATE,fd,0); if(data==MAP_FAILED){perror("mmap");return 2;}
 int nt=atoi(argv[2]); std::vector<std::vector<U>> threadcounts(nt,std::vector<U>(1U<<21)); std::atomic<int> next{0}; std::vector<std::thread> threads;
 for(int t=0;t<nt;t++)threads.emplace_back([&,t]{ auto& cnt=threadcounts[t]; for(;;){int block=next.fetch_add(1); if(block>=70)break; U state=0; uint64_t off=block*(BLOCK/8); for(uint64_t j=0;j<BLOCK/8;j++){uint8_t b=data[off+j]; for(int z=7;z>=0;--z){int bit=(b>>z)&1;if(j*8+7-z>=K)++cnt[(state<<1)|bit]; state=((state<<1)|bit)&MASK;}}}});
 for(auto& th:threads)th.join();threads.clear();
 std::vector<uint64_t> all(1U<<21);for(auto& cnt:threadcounts){for(U j=0;j<(1U<<21);j++)all[j]+=cnt[j];}threadcounts.clear();
 std::array<std::vector<uint8_t>,J> pred; std::array<std::vector<double>,5> probs;
 uint64_t tr0=0,tr1=0; for(U j=0;j<(1U<<21);j+=2){tr0+=all[j];tr1+=all[j+1];}double q=double(tr1)/double(tr0+tr1); printf("TRAINQ,%.12g\n",q);
 for(int a=0;a<J;a++){int m=ms[a];std::vector<uint64_t> cnt(1U<<(m+1));for(U i=0;i<(1U<<21);i++)cnt[i&((1U<<(m+1))-1)]+=all[i]; pred[a].resize(1U<<m);if(a<5) probs[a].resize(1U<<m);uint64_t c0=0;for(U i=0;i<(1U<<m);i++){pred[a][i]=cnt[2*i+1]>=cnt[2*i];if(a<5)probs[a][i]=(double(cnt[2*i+1])+0.5)/double(cnt[2*i]+cnt[2*i+1]+1);c0+=!pred[a][i];} printf("MODEL,%d,%llu\n",m,(unsigned long long)c0);}
 std::array<Out,20> outs; std::array<std::array<U,8192>,20> hist{}; next=0;
 for(int t=0;t<nt;t++) threads.emplace_back([&]{for(;;){int block=next.fetch_add(1);if(block>=20)break;Out out;U state=0;uint64_t off=(80+block)*(BLOCK/8);for(uint64_t j=0;j<BLOCK/8;j++){uint8_t b=data[off+j];for(int z=7;z>=0;--z){int bit=(b>>z)&1;if(j*8+7-z>=K){out.total++;out.ones+=bit;hist[block][((state&4095)<<1)|bit]++;for(int a=0;a<J;a++){int y=pred[a][state&((1U<<ms[a])-1)];out.correct[a]+=(y==bit);out.predicted_zero[a]+=(!y);out.zero_correct[a]+=(!y && !bit);}}state=((state<<1)|bit)&MASK;}}outs[block]=out;}});
 for(auto& th:threads)th.join();
 for(int i=0;i<20;i++){auto&o=outs[i];printf("BLOCK,%d,%llu,%llu",i,(unsigned long long)o.total,(unsigned long long)o.ones);for(int a=0;a<J;a++)printf(",%llu,%llu,%llu",(unsigned long long)o.correct[a],(unsigned long long)o.predicted_zero[a],(unsigned long long)o.zero_correct[a]);puts("");}
 for(int b=0;b<20;b++){printf("SCORE,%d",b);for(int a=0;a<5;a++){double gain=0;int m=ms[a];for(U j=0;j<8192;j++){if(hist[b][j]==0)continue;U ctx=(j>>1)&((1U<<m)-1);double p=probs[a][ctx];gain+=hist[b][j]*((j&1)?log(p/q):log((1-p)/(1-q)));}printf(",%.12g",gain);}puts("");}
 munmap((void*)data,N/8);close(fd);
}

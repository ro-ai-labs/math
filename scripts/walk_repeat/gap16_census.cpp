#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <thread>
#include <unistd.h>
#include <vector>
using U128=unsigned __int128;
struct Stat { uint64_t count=0, first=0, last=0, mn=UINT64_MAX, mx=0; U128 sq=0; };
std::string decimal(U128 x) { if (!x) return "0"; std::string s; while(x) {s.push_back('0'+x%10);x/=10;} std::reverse(s.begin(),s.end()); return s; }
int main(int argc,char** argv) {
 if(argc!=5){std::cerr<<"usage: gap16_census file bitcount output.csv threads\n";return 1;}
 uint64_t n=std::stoull(argv[2]); int nt=std::stoi(argv[4]); if(nt<1 || nt>256){std::cerr<<"invalid thread count\n";return 1;}
 int fd=open(argv[1],O_RDONLY); if(fd<0){perror("open");return 1;} struct stat fs; if(fstat(fd,&fs)||uint64_t(fs.st_size)<(n+7)/8){std::cerr<<"short input\n";return 1;}
 if(n<16){std::cerr<<"need at least 16 bits\n";return 1;}
 size_t bytes=(n+7)/8; const auto* data=(const unsigned char*)mmap(nullptr,bytes,PROT_READ,MAP_PRIVATE,fd,0); if(data==MAP_FAILED){perror("mmap");return 1;}
 const uint64_t windows=n-15; if((uint64_t)nt>windows)nt=windows;
 std::vector<std::vector<Stat>> chunk(nt,std::vector<Stat>(65536)); std::vector<std::thread> jobs;
 for(int t=0;t<nt;t++)jobs.emplace_back([&,t]{
  uint64_t start=(U128)windows*t/nt, end=(U128)windows*(t+1)/nt;
  uint32_t key=0; for(uint64_t j=start;j<start+16;j++) key=(key<<1)|((data[j>>3]>>(7-(j&7)))&1);
  for(uint64_t pos=start;pos<end;pos++){
   Stat& s=chunk[t][key]; if(s.count){uint64_t d=pos-s.last; s.sq+=(U128)d*d; s.mn=std::min(s.mn,d); s.mx=std::max(s.mx,d);}else{s.first=pos;} s.last=pos;s.count++;
   if(pos+1<end){uint64_t j=pos+16; key=((key<<1)&65535)|((data[j>>3]>>(7-(j&7)))&1);}
  }
  std::fprintf(stderr,"chunk %d/%d done\n",t+1,nt);
 });
 for(auto& job:jobs)job.join(); munmap((void*)data,bytes);close(fd);
 std::vector<Stat> all(65536);
 for(int t=0;t<nt;t++)for(int k=0;k<65536;k++){auto& a=all[k];auto& b=chunk[t][k];if(!b.count)continue; if(a.count){uint64_t d=b.first-a.last;a.sq+=(U128)d*d;a.mn=std::min(a.mn,d);a.mx=std::max(a.mx,d);}else a.first=b.first; a.last=b.last;a.count+=b.count;a.sq+=b.sq;a.mn=std::min(a.mn,b.mn);a.mx=std::max(a.mx,b.mx);}
 struct Row{int key;long double mean,sd,cv;};std::vector<Row> rows; rows.reserve(65536);
 for(int k=0;k<65536;k++){const auto&s=all[k];long double mean=0,sd=0,cv=std::numeric_limits<long double>::infinity();if(s.count>1){mean=(long double)(s.last-s.first)/(s.count-1);long double var=(long double)s.sq/(s.count-1)-mean*mean;sd=sqrtl(std::max((long double)0,var));cv=sd/mean;}rows.push_back({k,mean,sd,cv});}
 std::sort(rows.begin(),rows.end(),[](auto&a,auto&b){return a.cv!=b.cv?a.cv<b.cv:a.key<b.key;});
 std::ofstream out(argv[3]);if(!out){std::cerr<<"cannot open output\n";return 1;}out<<"pattern,count,first_bit_offset,last_bit_offset,gap_count,gap_mean,population_std,cv,min_gap,max_gap,sum_gap_squared\n";out<<std::setprecision(17);
 for(const auto&r:rows){const auto&s=all[r.key];for(int i=15;i>=0;i--)out<<((r.key>>i)&1);out<<','<<s.count<<',';if(s.count)out<<s.first<<','<<s.last;else out<<',';out<<','<<(s.count?s.count-1:0)<<',';if(s.count>1)out<<r.mean<<','<<r.sd<<','<<r.cv<<','<<s.mn<<','<<s.mx;else out<<",,,,";out<<','<<decimal(s.sq)<<'\n';}
}

// Independent uniform field-coordinate comparisons; packed MSB-first.
// c++ -O3 -std=c++17 null_generator.cpp -lcrypto -o null_generator
#include <openssl/evp.h>
#include <sys/random.h>
#include <fcntl.h>
#include <unistd.h>
#include <array>
#include <cerrno>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
using Byte=unsigned char;
using Md=std::unique_ptr<EVP_MD_CTX,decltype(&EVP_MD_CTX_free)>;
using Cipher=std::unique_ptr<EVP_CIPHER_CTX,decltype(&EVP_CIPHER_CTX_free)>;
void check(bool x,const char* s){if(!x)throw std::runtime_error(s);}
std::string hex(const Byte* p,size_t n){std::ostringstream o;for(size_t i=0;i<n;++i)o<<std::hex<<std::setw(2)<<std::setfill('0')<<unsigned(p[i]);return o.str();}
Byte digit(char c){if(c>='0'&&c<='9')return c-'0';if(c>='a'&&c<='f')return c-'a'+10;if(c>='A'&&c<='F')return c-'A'+10;throw std::runtime_error("invalid seed hex");}
std::array<Byte,32> unhex(const std::string& s){check(s.size()==64,"seed must be 64 hex digits");std::array<Byte,32>a{};for(int i=0;i<32;++i)a[i]=(digit(s[2*i])<<4)|digit(s[2*i+1]);return a;}
void osrandom(Byte* buf,size_t n){while(n){ssize_t z=getrandom(buf,n,0);if(z<0&&errno==EINTR)continue;check(z>0,"getrandom failed");buf+=z;n-=z;}}
struct Random {
 std::vector<Byte> buf=std::vector<Byte>(1<<20),zero=std::vector<Byte>(1<<20,0);size_t pos=buf.size();
 Cipher cipher{nullptr,EVP_CIPHER_CTX_free};
 Random(const std::string& seed,const std::string& stream){
  if(seed.empty())return;
  auto k=unhex(seed); Md h(EVP_MD_CTX_new(),EVP_MD_CTX_free);std::array<Byte,32> key{};unsigned len=0;
  check(h&&EVP_DigestInit_ex(h.get(),EVP_sha256(),nullptr),"SHA init failed");
  const std::string domain="secp256k1-null-comparison-v1";
  check(EVP_DigestUpdate(h.get(),domain.data(),domain.size())&&EVP_DigestUpdate(h.get(),k.data(),k.size())&&EVP_DigestUpdate(h.get(),stream.data(),stream.size())&&EVP_DigestFinal_ex(h.get(),key.data(),&len),"SHA failed");
  cipher.reset(EVP_CIPHER_CTX_new());std::array<Byte,16> iv{};
  check(cipher&&EVP_EncryptInit_ex(cipher.get(),EVP_aes_256_ctr(),nullptr,key.data(),iv.data()),"AES init failed");
 }
 void get32(Byte* out){if(pos==buf.size()){
  if(cipher){int n=0;check(EVP_EncryptUpdate(cipher.get(),buf.data(),&n,zero.data(),zero.size())&&n==int(buf.size()),"AES failed");}
  else {osrandom(buf.data(),buf.size());}
  pos=0;}
  std::memcpy(out,buf.data()+pos,32);pos+=32;}
};
int main(int argc,char**argv){try{
 std::string seed,stream,out,bitsarg;
 for(int i=1;i<argc;i++){check(i+1<argc,"missing option value");std::string k=argv[i++],v=argv[i];
  if(k=="--seed")seed=v;else if(k=="--stream")stream=v;else if(k=="--output")out=v;else if(k=="--bits")bitsarg=v;else throw std::runtime_error("unknown option");}
 check(!out.empty()&&!bitsarg.empty()&&!stream.empty(),"usage: --bits N --output PATH --stream ID [--seed 64_HEX]");
 check(bitsarg.find_first_not_of("0123456789")==std::string::npos,"invalid bits");
 size_t pos=0;uint64_t bits=std::stoull(bitsarg,&pos);check(pos==bitsarg.size()&&bits>0&&bits<UINT64_MAX,"invalid bits");
 for(char c:stream)check((c>='a'&&c<='z')||(c>='A'&&c<='Z')||(c>='0'&&c<='9')||c=='-'||c=='_'||c=='.',"unsafe stream id");
 Random rng(seed,stream);
 int fd=open(out.c_str(),O_WRONLY|O_CREAT|O_EXCL,0666);check(fd>=0,"cannot create output (already exists or permission denied)");
 FILE* file=fdopen(fd,"wb");check(file!=nullptr,"cannot open output stream");auto p=unhex("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f");
 uint64_t rejected=0,ties=0;std::array<Byte,32>a{},b{};
 auto draw=[&](std::array<Byte,32>& x){do{rng.get32(x.data());if(std::memcmp(x.data(),p.data(),32)<0)return;++rejected;}while(true);};
 Md digest(EVP_MD_CTX_new(),EVP_MD_CTX_free);check(digest&&EVP_DigestInit_ex(digest.get(),EVP_sha256(),nullptr),"digest init failed");
 std::vector<Byte> output;output.reserve(1<<20);
 auto flush=[&](){if(output.empty())return;check(fwrite(output.data(),1,output.size(),file)==output.size(),"write failed");check(EVP_DigestUpdate(digest.get(),output.data(),output.size()),"digest failed");output.clear();};
 draw(a);Byte packed=0;
 for(uint64_t i=0;i<bits;++i){draw(b);int cmp=std::memcmp(b.data(),a.data(),32);ties+=cmp==0;if(cmp>0)packed|=Byte(1u<<(7-(i&7)));a=b;
  if((i&7)==7||i+1==bits){output.push_back(packed);packed=0;if(output.size()==output.capacity())flush();}}
 flush();check(fclose(file)==0,"close failed");std::array<Byte,32> hash{};unsigned n=0;check(EVP_DigestFinal_ex(digest.get(),hash.data(),&n),"digest final failed");
 std::cout<<"{\"mode\":\""<<(seed.empty()?"os_random":"aes256ctr_pseudorandom")<<"\",\"stream\":\""<<stream<<"\",\"bits\":"<<bits<<",\"values_accepted\":"<<(bits+1)<<",\"field_rejections\":"<<rejected<<",\"ties\":"<<ties<<",\"sha256\":\""<<hex(hash.data(),32)<<"\"";
 if(!seed.empty())std::cout<<",\"seed_hex\":\""<<hex(unhex(seed).data(),32)<<"\"";
 std::cout<<"}\n";return 0;
 }catch(const std::exception&e){std::cerr<<"error: "<<e.what()<<"\n";return 1;}}

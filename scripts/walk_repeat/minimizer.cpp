// Exact minimizer candidate index for packed, MSB-first comparison walks.
// A length >= Lmin repeat contains an entire w=Lmin-k+1 k-mer window.
// Its leftmost minimum k-mer is selected in both occurrences. Distinct
// pairs are emitted only from the leftmost global minimum of their maximal
// match, so shifted anchors cannot duplicate a maximal pair.
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <deque>
#include <fcntl.h>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using boost::multiprecision::cpp_int;
using u64=uint64_t;
struct Walk { string id,component,path,scalar; u64 start=0,len=0; int fd=-1; size_t bytes=0; const uint8_t* mem=nullptr; };
struct Rec { uint32_t key,walk; u64 pos; };
static_assert(sizeof(Rec)==16);
static vector<string> split(const string&s){vector<string> r;size_t p=0;while(true){size_t q=s.find('\t',p);r.push_back(s.substr(p,q==string::npos?q:q-p));if(q==string::npos)break;p=q+1;}return r;}
static string quote(const string&s){string r="\"";for(unsigned char c:s){if(c=='\\'||c=='\"'){r+='\\';r+=char(c);}else if(c<32)throw runtime_error("control character in identifier");else r+=char(c);}return r+'\"';}
static u64 decimal(const string&s){if(s.empty()||s.find_first_not_of("0123456789")!=string::npos)throw runtime_error("invalid nonnegative decimal");return stoull(s);}
static cpp_int unhex(const string&input){string s=input;if(s.size()>2&&s[0]=='0'&&(s[1]=='x'||s[1]=='X'))s=s.substr(2);if(s.empty())throw runtime_error("empty scalar hex");cpp_int n=0;for(char c:s){ int d=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;if(d<0)throw runtime_error("invalid scalar hex");n=(n<<4)+d;}return n;}
static string hex256(cpp_int n){string s;do {unsigned d=(n&15).convert_to<unsigned>();s.push_back("0123456789abcdef"[d]);n>>=4;} while(n!=0);while(s.size()<64)s.push_back('0');reverse(s.begin(),s.end());return s;}
static cpp_int group_order(){return unhex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");}
static vector<Walk> manifest(const string&path){ifstream f(path);if(!f)throw runtime_error("cannot open manifest");string line;if(!getline(f,line))throw runtime_error("empty manifest");if(!line.empty()&&line.back()==13)line.pop_back();auto h=split(line);const vector<string> expected={"walk_id","component_id","path","bit_offset","bit_length","start_scalar_hex"};if(h!=expected)throw runtime_error("manifest columns must be walk_id, component_id, path, bit_offset, bit_length, start_scalar_hex");vector<Walk> out;while(getline(f,line)){if(!line.empty()&&line.back()==13)line.pop_back();if(line.empty())continue;auto v=split(line);if(v.size()!=6)throw runtime_error("invalid TSV row");Walk a;a.id=v[0];a.component=v[1];a.path=v[2];a.start=decimal(v[3]);a.len=decimal(v[4]);a.scalar=v[5];if(a.id.empty()||a.component.empty()||!a.len)throw runtime_error("empty identity or component");if(!a.scalar.empty())(void)unhex(a.scalar);for(auto& x:out)if(x.component==a.component)throw runtime_error("duplicate component_id");a.fd=open(a.path.c_str(),O_RDONLY);if(a.fd<0)throw runtime_error("open failed: "+a.path);struct stat st{};if(fstat(a.fd,&st)||st.st_size<=0)throw runtime_error("cannot stat/map input");a.bytes=st.st_size;if(a.start>u64(a.bytes)*8||a.len>u64(a.bytes)*8-a.start)throw runtime_error("bit range exceeds file");a.mem=(const uint8_t*)mmap(nullptr,a.bytes,PROT_READ,MAP_PRIVATE,a.fd,0);if(a.mem==MAP_FAILED)throw runtime_error("mmap failed");out.push_back(a);}if(out.empty())throw runtime_error("no walks");return out;}
static inline unsigned bit(const Walk&w,u64 p){p+=w.start;return (w.mem[p>>3]>>(7-(p&7)))&1;}
// Returns width bits in the low end. Calls only use in-bounds bits.
static u64 readbits(const Walk&w,u64 p,int width){u64 z=0;while(width){u64 x=w.start+p;int take=min(width,8-int(x&7));int sh=8-int(x&7)-take;unsigned v=(w.mem[x>>3]>>sh)&((1u<<take)-1);z=(z<<take)|v;p+=take;width-=take;}return z;}
struct Ext {u64 a,b,len;};
static Ext extend(const Walk&a,u64 p,const Walk&b,u64 q){u64 left=0,right=0,lim=min(p,q);while(left<lim){int n=min<u64>(64,lim-left);u64 d=readbits(a,p-left-n,n)^readbits(b,q-left-n,n);if(d){left+=__builtin_ctzll(d);break;}left+=n;}lim=min(a.len-p,b.len-q);while(right<lim){int n=min<u64>(64,lim-right);u64 d=readbits(a,p+right,n)^readbits(b,q+right,n);if(d){right+=n-(64-__builtin_clzll(d));break;}right+=n;}return {p-left,q-left,left+right};}
static uint32_t mix(uint32_t x){x^=x>>16;x*=0x7feb352d;x^=x>>15;x*=0x846ca68b;x^=x>>16;return x;}
static void side(ostream&out,const Walk&w,u64 pos){out<<"{\"walk_id\":"<<quote(w.id)<<",\"component_id\":"<<quote(w.component)<<",\"bit_offset\":"<<pos<<",\"start_scalar_hex\":"<<(w.scalar.empty()?"null":quote(hex256(unhex(w.scalar)%group_order())))<<",\"abs_scalar_hex\":";if(w.scalar.empty())out<<"null";else out<<quote(hex256((unhex(w.scalar)+pos)%group_order()));out<<"}";}
static void emit(ostream&out,const Walk&a,const Walk&b,const Ext&e){bool overlap=a.component==b.component && (e.b-e.a<e.len);u64 changes=0,prev=0;out<<"{\"length_bits\":"<<e.len<<",\"pattern_bits\":\"";for(u64 z=0;z<e.len;z++){unsigned v=bit(a,e.a+z);if(z && v!=prev)changes++;prev=v;out<<v;}out<<"\",\"alternating_fraction\":"<<setprecision(17)<<(e.len>1?double(changes)/double(e.len-1):0)<<",\"left\":";side(out,a,e.a);out<<",\"right\":";side(out,b,e.b);out<<",\"overlap\":"<<(overlap?"true":"false")<<",\"distance_bits\":";if(a.component==b.component)out<<(e.b-e.a);else out<<"null";out<<",\"delta_mod_n_hex\":";if(a.scalar.empty()||b.scalar.empty())out<<"null";else {cpp_int d=(unhex(b.scalar)+e.b-unhex(a.scalar)-e.a)%group_order();if(d<0)d+=group_order();out<<quote(hex256(d));}out<<"}\n";if(!out)throw runtime_error("output write failed");}
int main(int argc,char**argv){try{
 if(argc<4||argc>5){cerr<<"usage: minimizer MANIFEST.tsv L_MIN OUTPUT.jsonl [PASSES]\n";return 2;}const u64 k=32;u64 L=decimal(argv[2]);u64 passes64=argc==5?decimal(argv[4]):1;if(passes64>numeric_limits<unsigned>::max())throw runtime_error("too many passes");unsigned passes=unsigned(passes64);if(L<k||!passes)throw runtime_error("L_MIN must be >=32 and PASSES positive");u64 window=L-k+1;auto walks=manifest(argv[1]);ofstream out(argv[3]);if(!out)throw runtime_error("cannot open output");u64 total_anchors=0,emitted=0;
 for(unsigned pass=0;pass<passes;pass++) {vector<Rec> records;
  for(uint32_t wi=0;wi<walks.size();wi++){const auto&w=walks[wi];if(w.len<L)continue;deque<pair<uint32_t,u64>> dq;u64 end=w.len-k;uint32_t key=uint32_t(readbits(w,0,k));u64 last=numeric_limits<u64>::max();for(u64 p=0;p<=end;p++){if(p)key=(key<<1)|bit(w,p+k-1);while(!dq.empty()&&dq.back().first>key)dq.pop_back();dq.emplace_back(key,p);while(dq.front().second+window<=p)dq.pop_front();if(p+1>=window){auto m=dq.front();if(m.second!=last){last=m.second;if(mix(m.first)%passes==pass)records.push_back({m.first,wi,m.second});}}}}
  total_anchors+=records.size();sort(records.begin(),records.end(),[](const Rec&a,const Rec&b){if(a.key!=b.key)return a.key<b.key;if(a.walk!=b.walk)return a.walk<b.walk;return a.pos<b.pos;});
  for(size_t begin=0;begin<records.size();){size_t end=begin+1;while(end<records.size()&&records[end].key==records[begin].key)end++;for(size_t i=begin;i<end;i++)for(size_t j=i+1;j<end;j++){const auto&u=records[i];const auto&v=records[j];const Walk&a=walks[u.walk];const Walk&b=walks[v.walk];Ext e=extend(a,u.pos,b,v.pos);if(e.len<L)continue; // Require the leftmost globally minimum 32-mer of the maximal match.
    uint32_t m=uint32_t(readbits(a,e.a,k));u64 first=0;uint32_t rolling=m;for(u64 t=1;t+k<=e.len;t++){rolling=(rolling<<1)|bit(a,e.a+t+k-1);if(rolling<m){m=rolling;first=t;}}if(m!=u.key||u.pos-e.a!=first||v.pos-e.b!=first)continue;emit(out,a,b,e);emitted++;}begin=end;}
  cerr<<"pass "<<pass+1<<"/"<<passes<<" anchors="<<records.size()<<" emitted_so_far="<<emitted<<"\n";
 }
 cerr<<"total_anchors="<<total_anchors<<" emitted="<<emitted<<"\n";for(auto&w:walks){munmap((void*)w.mem,w.bytes);close(w.fd);}return 0;
 }catch(const exception&e){cerr<<"error: "<<e.what()<<"\n";return 1;}}

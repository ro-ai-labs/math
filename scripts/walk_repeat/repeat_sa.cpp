#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using u32=uint32_t;using u64=uint64_t;using boost::multiprecision::cpp_int;
constexpr u32 NIL=UINT32_MAX;
struct Component {string walk,id,path,scalar;u64 file_offset,len;u32 start;};
struct Match {u32 a,b,len;bool overlap;};
string escape_json(const string& s){ostringstream o;o<<'"';for(unsigned char c:s){switch(c){case '"':o<<"\\\"";break;case '\\':o<<"\\\\";break;case '\n':o<<"\\n";break;case '\r':o<<"\\r";break;case '\t':o<<"\\t";break;default:if(c<32){static const char* h="0123456789abcdef";o<<"\\u00"<<h[c>>4]<<h[c&15];}else o<<c;}}o<<'"';return o.str();}
vector<string> split(const string& s){vector<string> r;size_t p=0;while(true){size_t q=s.find('\t',p);r.push_back(s.substr(p,q==string::npos?q:q-p));if(q==string::npos)break;p=q+1;}return r;}
u64 decimal(const string& s){if(s.empty()||s.find_first_not_of("0123456789")!=string::npos)throw runtime_error("invalid nonnegative integer: "+s);size_t pos;u64 x=stoull(s,&pos);if(pos!=s.size())throw runtime_error("invalid integer");return x;}
cpp_int hexi(const string& v){if(v.empty())throw runtime_error("empty hex scalar");cpp_int x=0;for(char c:v){int a=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;if(a<0)throw runtime_error("invalid scalar hex");x=(x<<4)+a;}return x;}
string scalar_add(const string& scalar,u64 offset){if(scalar.empty())return "null";static cpp_int order=hexi("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");cpp_int x=(hexi(scalar)+offset)%order;ostringstream o;o<<hex<<x;return escape_json(o.str());}
vector<u32> suffix_array(const vector<u32>& s,u32 alphabet){
 size_t n=s.size();vector<u32> sa(n),rank(n),a(n),b(n),nr(n),count(n+4);iota(sa.begin(),sa.end(),0);for(size_t i=0;i<n;i++)rank[i]=s[i];u32 classes=alphabet;
 for(u64 k=1;;k*=2){
  fill(count.begin(),count.begin()+classes+1,0);for(u32 i:sa)count[i+k<n?rank[i+k]+1:0]++;u32 sum=0;for(u32 j=0;j<=classes;j++){u32 c=count[j];count[j]=sum;sum+=c;}for(u32 i:sa)a[count[i+k<n?rank[i+k]+1:0]++]=i;
  fill(count.begin(),count.begin()+classes+1,0);for(u32 i:a)count[rank[i]+1]++;sum=0;for(u32 j=0;j<=classes;j++){u32 c=count[j];count[j]=sum;sum+=c;}for(u32 i:a)b[count[rank[i]+1]++]=i;
  nr[b[0]]=0;u32 cls=1;for(size_t j=1;j<n;j++){u32 x=b[j-1],y=b[j];if(rank[x]!=rank[y]||(x+k<n?rank[x+k]+1:0)!=(y+k<n?rank[y+k]+1:0))cls++;nr[y]=cls-1;}sa.swap(b);rank.swap(nr);classes=cls;if(classes==n)break;if(k>n)throw runtime_error("suffix sort did not converge");
 }
 return sa;
}
int main(int argc,char**argv){try{
 string manifest,output,allout;u32 top=200,minlen=0;
 for(int i=1;i<argc;i++){string a=argv[i];if(i+1==argc)throw runtime_error("missing option value");string v=argv[++i];if(a=="--manifest")manifest=v;else if(a=="--output")output=v;else if(a=="--top"){auto n=decimal(v);if(n>UINT32_MAX)throw runtime_error("top too large");top=n;}else if(a=="--min-length"){auto n=decimal(v);if(!n||n>UINT32_MAX)throw runtime_error("min-length must be positive");minlen=n;}else if(a=="--all-output")allout=v;else throw runtime_error("unknown option "+a);}
 if(manifest.empty()||output.empty()||(minlen==0)!=allout.empty())throw runtime_error("usage: repeat_sa --manifest TSV --output JSON [--top K] [--min-length N --all-output JSONL]");
 ifstream mf(manifest);if(!mf)throw runtime_error("cannot open manifest");string line;if(!getline(mf,line))throw runtime_error("empty manifest");if(!line.empty()&&line.back()=='\r')line.pop_back();if(line!="walk_id\tcomponent_id\tpath\tbit_offset\tbit_length\tstart_scalar_hex")throw runtime_error("invalid manifest header");
 vector<Component> c;unordered_set<string> ids;u64 total=0;
 while(getline(mf,line)){if(!line.empty()&&line.back()=='\r')line.pop_back();if(line.empty())continue;auto v=split(line);if(v.size()!=6||v[0].empty()||v[1].empty()||v[2].empty()||!ids.insert(v[1]).second)throw runtime_error("invalid manifest row or repeated component ID");u64 off=decimal(v[3]),len=decimal(v[4]);if(!len||off>UINT64_MAX-len)throw runtime_error("invalid bit range");if(!v[5].empty())hexi(v[5]);if(total+len+1>=UINT32_MAX)throw runtime_error("input too large for 32-bit suffix array");c.push_back({v[0],v[1],v[2],v[5],off,len,(u32)total});total+=len+1;}
 if(c.empty())throw runtime_error("empty manifest");
 vector<u32> text(total);u64 input_bits=0;
 u32 separator=0, zero_symbol=c.size();
 for(auto& q:c){ifstream f(q.path,ios::binary|ios::ate);if(!f)throw runtime_error("cannot open "+q.path);u64 bytes=f.tellg();if((q.file_offset+q.len)/8+((q.file_offset+q.len)%8!=0)>bytes)throw runtime_error("bit range exceeds file: "+q.path);u64 first=q.file_offset/8,last=(q.file_offset+q.len)/8+((q.file_offset+q.len)%8!=0);vector<uint8_t> buf(last-first);f.seekg(first);if(!f.read((char*)buf.data(),buf.size()))throw runtime_error("short read");for(u64 i=0;i<q.len;i++){u64 j=q.file_offset%8+i;text[q.start+i]=zero_symbol+((buf[j/8]>>(7-j%8))&1);}text[q.start+q.len]=separator++;input_bits+=q.len;}
 vector<u32> sa=suffix_array(text,zero_symbol+2),rank(total);for(u32 i=0;i<total;i++)rank[sa[i]]=i;
 vector<u32> rem(total);for(const auto&q:c)for(u32 i=0;i<q.len;i++)rem[q.start+i]=q.len-i;
 vector<u32> lcp(total);u32 h=0;for(u32 p=0;p<total;p++){u32 r=rank[p];if(!r){h=0;continue;}u32 q=sa[r-1];while(u64(p)+h<total&&u64(q)+h<total&&text[p+h]==text[q+h])h++;lcp[r]=min({h,rem[p],rem[q]});if(h)h--;}
 vector<u32>().swap(rank);vector<u32>().swap(rem);
 vector<u32> buckets(total+1,NIL),edgeNext(total,NIL);u32 maxl=0;for(u32 i=1;i<total;i++)if(lcp[i]){u32 x=lcp[i];edgeNext[i]=buckets[x];buckets[x]=i;maxl=max(maxl,x);}vector<u32>().swap(lcp);
 vector<u32> parent(total),next(total,NIL);iota(parent.begin(),parent.end(),0);array<vector<u32>,3> heads,tails;for(int z=0;z<3;z++){heads[z].assign(total,NIL);tails[z].assign(total,NIL);}
 for(u32 r=0;r<total;r++){u32 p=sa[r];if(text[p]<zero_symbol)continue;int z=(p==0||text[p-1]<zero_symbol)?2:text[p-1]-zero_symbol;heads[z][r]=tails[z][r]=r;}
 auto root=[&](u32 x){while(parent[x]!=x){parent[x]=parent[parent[x]];x=parent[x];}return x;};
 auto comp=[&](u32 p)->size_t{auto it=upper_bound(c.begin(),c.end(),p,[](u32 x,const Component& y){return x<y.start;});if(it==c.begin())throw runtime_error("position before first component");return size_t(it-c.begin()-1);};
 auto jsonify=[&](const Match&m){size_t ca=comp(m.a),cb=comp(m.b);const auto&A=c[ca],&B=c[cb];u64 oa=m.a-A.start,ob=m.b-B.start;string bits;bits.reserve(m.len);u64 ones=0,transitions=0;for(u32 i=0;i<m.len;i++){char bit='0'+text[m.a+i]-zero_symbol;if(i&&bits.back()!=bit)transitions++;bits.push_back(bit);ones+=bit=='1';}string pre=bits.substr(0,64);auto side=[&](const Component&q,u64 off){ostringstream o;o<<"{\"walk_id\":"<<escape_json(q.walk)<<",\"component_id\":"<<escape_json(q.id)<<",\"start_scalar_hex\":"<<(q.scalar.empty()?"null":escape_json(q.scalar))<<",\"bit_offset\":"<<off<<",\"abs_scalar_hex\":"<<scalar_add(q.scalar,off)<<"}";return o.str();};ostringstream o;o<<"{\"length_bits\":"<<m.len<<",\"pattern_bits\":"<<escape_json(bits)<<",\"pattern_prefix\":"<<escape_json(pre)<<",\"ones_fraction\":"<<setprecision(17)<<double(ones)/m.len<<",\"alternating_fraction\":";if(m.len>1)o<<setprecision(17)<<double(transitions)/(m.len-1);else o<<"null";o<<",\"left\":"<<side(A,oa)<<",\"right\":"<<side(B,ob)<<",\"overlap\":"<<(m.overlap?"true":"false")<<",\"distance_bits\":"<<(ca==cb?to_string(ob-oa):"null")<<",\"delta_mod_n_hex\":";if(A.scalar.empty()||B.scalar.empty())o<<"null";else{static cpp_int order=hexi("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");cpp_int x=((hexi(B.scalar)+ob)-(hexi(A.scalar)+oa))%order;if(x<0)x+=order;ostringstream d;d<<hex<<x;o<<escape_json(d.str());}o<<"}";return o.str();};
 ofstream all;if(!allout.empty()){all.open(allout);if(!all)throw runtime_error("cannot open all-output");}vector<Match> overlap,disjoint;u64 emitted=0;
 for(u32 len=maxl;len>0;len--){
  if(overlap.size()>=top&&disjoint.size()>=top&&(!minlen||len<minlen))break;
  for(u32 e=buckets[len];e!=NIL;e=edgeNext[e]){
   u32 x=root(e-1),y=root(e);if(x==y)throw runtime_error("invalid union edge");
   for(int a=0;a<3;a++)for(int b=0;b<3;b++){if(a==b&&a!=2)continue;
    for(u32 i=heads[a][x];i!=NIL;i=next[i])for(u32 j=heads[b][y];j!=NIL;j=next[j]){
     u32 p=sa[i],q=sa[j];if(p>q)swap(p,q);bool ov=comp(p)==comp(q)&&u64(q)<u64(p)+len;auto&list=ov?overlap:disjoint;bool want=list.size()<top;bool stream=minlen&&len>=minlen;if(!want&&!stream)continue;Match m{p,q,len,ov};if(want)list.push_back(m);if(stream){all<<jsonify(m)<<'\n';emitted++;}
    }
   }
   parent[y]=x;for(int z=0;z<3;z++)if(heads[z][y]!=NIL){if(heads[z][x]==NIL){heads[z][x]=heads[z][y];tails[z][x]=tails[z][y];}else{next[tails[z][x]]=heads[z][y];tails[z][x]=tails[z][y];}}
  }
 }
 if(all.is_open()){all.close();if(!all)throw runtime_error("error writing all-output");}
 ofstream out(output);if(!out)throw runtime_error("cannot open output");out<<"{\"algorithm\":\"suffix-array-lcp-union-find\",\"manifest\":"<<escape_json(manifest)<<",\"input_bits\":"<<input_bits<<",\"top_limit\":"<<top<<",\"min_length\":"<<(minlen?to_string(minlen):"null")<<",\"all_count\":"<<emitted<<",\"top_disjoint\":[";for(size_t i=0;i<disjoint.size();i++){if(i)out<<',';out<<jsonify(disjoint[i]);}out<<"],\"top_overlapping\":[";for(size_t i=0;i<overlap.size();i++){if(i)out<<',';out<<jsonify(overlap[i]);}out<<"]}\n";out.close();if(!out)throw runtime_error("error writing output");
 return 0;
 }catch(const exception&e){cerr<<"repeat_sa: "<<e.what()<<'\n';return 1;}}

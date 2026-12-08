// Fixed-generator-threshold comparisons, OpenSSL secp256k1. Bits are MSB-first.
// Build: g++ -O3 -Wno-deprecated-declarations -std=c++17 reference_walk.cpp -lcrypto -o reference_walk
// Usage: reference_walk START_SCALAR BIT_COUNT OUTPUT, with BIT_COUNT divisible by 8.
// Bit i is 1[x((START_SCALAR+i)G) > x(G)]. START_SCALAR >= 1.
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/bn.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr size_t BATCH=1024;
static void check(bool b,const char *s){if(!b)throw runtime_error(s);}
int main(int argc,char **argv){try{
 if(argc!=4) throw runtime_error("usage: reference_walk START_SCALAR BIT_COUNT OUTPUT");
 uint64_t start=stoull(argv[1]),count=stoull(argv[2]);
 check(start && count && !(count%8) && start<=UINT64_MAX-count,"invalid start/count");
 EC_GROUP* group=EC_GROUP_new_by_curve_name(NID_secp256k1); BN_CTX *ctx=BN_CTX_new();
 BIGNUM *k=BN_new(),*x=BN_new(),*reference=BN_new();
 check(group&&ctx&&k&&x&&reference,"allocation");
 const EC_POINT *G=EC_GROUP_get0_generator(group);
 check(EC_POINT_get_affine_coordinates(group,G,reference,nullptr,ctx),"G coordinate");
 EC_POINT *anchor=EC_POINT_new(group),*verify=EC_POINT_new(group);
 check(BN_set_word(k,start)&&EC_POINT_mul(group,anchor,k,nullptr,nullptr,ctx),"anchor");
 array<EC_POINT*,BATCH> offsets,points;
 for(size_t j=0;j<BATCH;++j){offsets[j]=EC_POINT_new(group);points[j]=EC_POINT_new(group);check(offsets[j]&&points[j],"allocation");
  check(j ? (j==1 ? EC_POINT_copy(offsets[j],G) : EC_POINT_add(group,offsets[j],offsets[j-1],G,ctx)) : EC_POINT_set_to_infinity(group,offsets[j]),"offsets");}
 check(EC_POINTs_make_affine(group,BATCH,offsets.data(),ctx),"offset affine");
 vector<unsigned char> out(count/8,0);
 for(uint64_t base=0;base<count;base+=BATCH){size_t n=min<uint64_t>(BATCH,count-base);
  for(size_t j=0;j<n;j++) check(EC_POINT_add(group,points[j],anchor,offsets[j],ctx),"addition");
  check(EC_POINTs_make_affine(group,n,points.data(),ctx),"point affine");
  for(size_t j=0;j<n;j++){check(EC_POINT_get_affine_coordinates(group,points[j],x,nullptr,ctx),"coordinate");
   if(BN_cmp(x,reference)>0)out[(base+j)/8]|=0x80u>>((base+j)%8);}
  if(base+n<count)check(EC_POINT_add(group,anchor,points[n-1],G,ctx),"next anchor");
 }
 // Verify independently computed scalar multiples across each output block.
 for(unsigned i=0;i<66;i++){uint64_t off=i==0?0:i==1?count-1:(uint64_t(i)*15485863ULL)%count;
  check(BN_set_word(k,start+off)&&EC_POINT_mul(group,verify,k,nullptr,nullptr,ctx)&&EC_POINT_get_affine_coordinates(group,verify,x,nullptr,ctx),"verification point");
  check((BN_cmp(x,reference)>0)==bool(out[off/8]&(0x80u>>(off%8))),"verification mismatch");}
 ofstream file(argv[3],ios::binary|ios::trunc);file.write(reinterpret_cast<const char*>(out.data()),out.size());file.close();check(bool(file),"write");
 for(auto pt:offsets)EC_POINT_free(pt);for(auto pt:points)EC_POINT_free(pt);
 EC_POINT_free(anchor);EC_POINT_free(verify);BN_free(k);BN_free(x);BN_free(reference);BN_CTX_free(ctx);EC_GROUP_free(group);
 return 0;
 }catch(const exception& e){cerr<<e.what()<<'\n';return 1;}}

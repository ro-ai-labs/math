#include <cstdint>
#include <cstdio>
#include <cstdlib>
int main(int argc,char **argv){
 if(argc!=3)return 1;
 FILE *in=fopen(argv[1],"rb"),*out=fopen(argv[2],"w");if(!in||!out)return 2;
 uint8_t bytes[1<<20];size_t n;uint16_t w=0;uint64_t bit=0;size_t hits=0;
 while((n=fread(bytes,1,sizeof(bytes),in))){for(size_t j=0;j<n;j++){auto b=bytes[j];for(int s=7;s>=0;s--,bit++){
 w=(uint16_t)((w<<1)|((b>>s)&1)); if(bit>=15&&w==0xe9b7){uint64_t start=bit-15; fprintf(out,"%llu\n",(unsigned long long)(start+1));if(++hits==10101){fclose(out);fclose(in);return 0;}}
 }}}
 fclose(out);fclose(in);return 3;
}

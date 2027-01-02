#include <cstdio>
#include <cstdint>
#include <vector>
#include <cassert>
using namespace std;
int main(){FILE*f=fopen("/tmp/next.bin","rb");assert(f);fseek(f,0,SEEK_END);size_t n=ftell(f)/4;rewind(f);vector<int32_t>a(n);assert(fread(a.data(),4,n,f)==n);fclose(f);size_t cycles=0,vertices=0;for(int32_t i=0;i<(int32_t)n;i++){if(a[i]<0)continue;int32_t p=-1,x=i;while(x>=0&&a[x]>=0){int32_t y=a[x];a[x]=-p-3;p=x;x=y;}if(x>=0&&a[x]<=-2){cycles++;size_t len=1;for(int32_t q=p;q!=x;q=-a[q]-3)len++;vertices+=len;printf("cycle at %d length %zu\n",x,len);}while(p>=0){int32_t q=-a[p]-3;a[p]=-1;p=q;}}printf("cycles %zu vertices %zu\n",cycles,vertices);}

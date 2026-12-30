#include <vector>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <chrono>
using namespace std;
int main(int argc,char**argv){
 int K=argc>1?atoi(argv[1]):4;bool edge_guard=argc>2;uint32_t N=1;for(int i=0;i<K;i++)N*=19;
 vector<uint32_t> e0(N),e1(N),ind(N+1);vector<unsigned char> live(N,1);
 vector<uint32_t> bad;bad.reserve(N);int p[12],lo[12],hi[12];
 for(uint32_t x=0;x<N;x++){
  uint32_t y=x;bool odd=false;for(int i=0;i<K;i++){p[i]=y%19;y/=19;odd|=p[i]&1;}
  if((!edge_guard&&!odd)||p[0]==0){live[x]=0;bad.push_back(x);}
  int c=0;for(int i=0;i<K;i++){int v=p[i]+c;lo[i]=v%10;c=v/10;}
  for(int inner=0;inner<=1;inner++){
   c=inner;for(int i=K-1;i>=0;i--){int v=p[i]+c;hi[i]=v%10;c=v/10;}
   uint32_t z=0,fac=1;bool safe=false;for(int i=0;i<K;i++){
     int v=(c?(i?hi[i-1]:1):hi[i]);int q=lo[i]+v;safe|=lo[i]!=v;z+=fac*q;fac*=19;
   }
   if(edge_guard&&!safe&&live[x]){live[x]=0;bad.push_back(x);}
   (inner?e1:e0)[x]=z;ind[z+1]++;
  }
 }
 for(uint32_t i=1;i<=N;i++)ind[i]+=ind[i-1];
 vector<uint32_t> rev(2*(size_t)N),off=ind;
 for(uint32_t x=0;x<N;x++){rev[off[e0[x]]++]=x;rev[off[e1[x]]++]=x;}
 for(size_t pos=0;pos<bad.size();pos++){
   auto y=bad[pos];for(uint32_t j=ind[y];j<ind[y+1];j++){
     auto x=rev[j];if(live[x]){live[x]=0;bad.push_back(x);}
   }
 }
 uint32_t cnt=N-bad.size();printf("K=%d states=%u closed_safe=%u\n",K,N,cnt);
 int shown=0;for(uint32_t x=0;x<N&&shown<5;x++)if(live[x]){uint32_t y=x;printf("witness ");for(int i=0;i<K;i++){printf("%u ",y%19);y/=19;}puts("");shown++;}
}

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using U=std::uint64_t;
U reverse10(U n) { U r=0; do {r=10*r+n%10;n/=10;}while(n);return r; }
int length(U n) {int d=0; do {++d;n/=10;}while(n);return d;}
U pow10(int m){U p=1;while(m--)p*=10;return p;}
long long residue(U n, int m){U B=pow10(m);return (long long)(n%B)-(long long)(n/B);}
int main(){
 for(int m=2;m<=4;m++){
  U B=pow10(m);long long K=m*m;std::map<int,U> hist;int best=0;std::vector<std::tuple<U,int,U,long long>> bestpath; U bestseed=0;
  for(U a=B/10;a<B;a++)for(long long e=-K;e<=K;e++){
   long long c=(long long)a+e;if(c<0||c>=(long long)B)continue;
   U n=a*B+c, seed=n;int last=m,count=0;std::vector<std::tuple<U,int,U,long long>> path;
   for(int t=0;t<=40;t++){
    U rev=reverse10(n); if(n==rev)break;
    int d=length(n);if(d>18)break;
    if(d%2==0&&d/2>last&&std::abs(residue(n,d/2))<=(d/2)*(d/2)){
      last=d/2; ++count;path.emplace_back(n,t,last,residue(n,last));
    }
    n+=rev;
   }
   hist[count]++; if(count>best){best=count;bestseed=seed;bestpath=path;}
  }
  std::cout<<"m="<<m<<" histogram";for(auto [k,v]:hist)std::cout<<" "<<k<<":"<<v;std::cout<<" best_seed="<<bestseed<<"\n";
  for(auto [n,t,w,e]:bestpath)std::cout<<"  t="<<t<<" n="<<n<<" m="<<w<<" E="<<e<<"\n";
 }
}

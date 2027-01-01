// Exact finite-width, arbitrary temporal multiple P53 direct center search.
// g++ -O3 -std=c++17 cap.cpp -o cap && ./cap 7
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
const int L[12]={1,0,0,1,0,1,0,1,1,0,1,0};
using W= array<int,32>;
// a[0..w-1] folded outer->inner; a[w] actual even center when ep=1.
// At each growth the cap length changes by +/-1, and stock absorbs two
// extra coefficient cells at odd->even growth. Ordinary normalization is exact.
bool step(W &a,int w,int &ep,int t){
 int p=L[t%12],g=t%4==0; int n=2*w+ep;
 if(n==0)return false; // only called with w>=1
 if(g&&ep&&a[0]!=9)return false;
 int d[65],c=p;
 for(int i=0;i<n;++i){int q=a[i<w?i:(i==w&&ep?w:n-1-i)];int s=q+c;c=s>=10;d[i]=s-10*c;}
 if(c!=1-p)return false;
 int lo=0,hi=n-1;
 if(g){if(ep){if(d[0]!=9*(1-p))return false;lo++;}else d[++hi]=9*p;ep^=1;}
 assert(hi-lo+1==2*w+ep);
 for(int i=0;i<w;++i)a[i]=d[lo+i]+d[hi-i];
 if(ep)a[w]=2*d[lo+w];
 return true;
}
uint64_t encode(const W&a,int w){uint64_t z=a[w]/2;for(int i=w-1;i>=1;--i)z=z*19+a[i];return z;}
W decode(uint64_t z,int w){W a{};a[0]=9;for(int i=1;i<w;++i){a[i]=z%19;z/=19;}a[w]=2*z;return a;}
int main(int argc,char**argv){int maxw=argc>1?atoi(argv[1]):6;int minw=argc>2?atoi(argv[2]):1;assert(maxw<=14&&minw>=1);
 for(int w=minw;w<=maxw;++w)for(int phase: {0,4}){
  uint64_t N=10;for(int i=1;i<w;++i)N*=19;
  unordered_map<uint64_t,uint64_t> edges;array<uint64_t,25> count{};
  for(uint64_t z=0;z<N;++z){W a=decode(z,w);int ep=1;count[0]++;int j=0;for(;j<24;++j){if(!step(a,w,ep,phase+j))break;count[j+1]++;}if(j==24&&a[0]==9){assert(ep==1);edges.emplace(z,encode(a,w));}}
  size_t e=edges.size(),cycles=0,maxcycle=0; // destructive pruning of paths; detects all directed cycles
  while(!edges.empty()){
   auto z=edges.begin()->first;unordered_map<uint64_t,size_t> local;vector<uint64_t> path;
   while(edges.count(z)&&!local.count(z)){local[z]=path.size();path.push_back(z);z=edges.at(z);}
   if(local.count(z)){size_t len=path.size()-local[z];cycles++;maxcycle=max(maxcycle,len);cout<<"WITNESS width="<<w<<" phase="<<phase<<" period="<<24*len<<" cap=";auto a=decode(z,w);for(int i=0;i<=w;++i)cout<<a[i]<<",";cout<<endl;}
   for(auto x:path)edges.erase(x);
  }
  cout<<"width "<<w<<" phase "<<phase<<" initial "<<N<<" edges "<<e<<" cycles "<<cycles<<" max "<<maxcycle<<" counts";for(auto x:count)cout<<" "<<x;cout<<endl;
 }
}

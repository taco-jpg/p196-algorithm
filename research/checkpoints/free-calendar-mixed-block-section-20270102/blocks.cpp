#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <chrono>
using U=uint64_t;
constexpr int L[12]={1,0,0,1,0,1,0,1,1,0,1,0};
constexpr int MAX=12;
struct Row {std::array<int,MAX> q{}; int d=0;};
U power19(int w){U n=1;while(w--)n*=19;return n;}
Row decode(U v,int w){Row r;for(int i=0;i<w;i++){r.q[i]=v%19;v/=19;}r.d=v;return r;}
U encode(const Row&r,int w){U n=r.d;for(int i=w-1;i>=0;i--)n=n*19+r.q[i];return n;}
// True center fixes the high carry and every high digit.
bool step(Row &r,int w,int t,int p){
 int g=t%4==0, s=p*g, l=L[t%12], h=1-l;
 int z0=g?(s?9*(1-l):9*l):-1;
 int A[MAX],B[MAX],c=l;
 for(int i=0;i<w;i++){int x=r.q[i]+c;A[i]=x%10;c=x/10;}
 int C=-1;
 if(p){int x=2*r.d+c;C=x%10;c=x/10;}
 for(int i=w-1;i>=0;i--){int x=r.q[i]+c;B[i]=x%10;c=x/10;}
 if(c!=h)return false;
 if(!g){for(int i=0;i<w;i++)r.q[i]=A[i]+B[i];r.d=p?C:0;}
 else if(!s){for(int i=0;i<w;i++)r.q[i]=A[i]+(i?B[i-1]:z0);r.d=w?B[w-1]:z0;}
 else {if((w?A[0]:C)!=z0)return false;for(int i=0;i<w;i++)r.q[i]=B[i]+(i+1<w?A[i+1]:C);r.d=0;}
 return true;
}
int main(int argc,char**argv){int W=argc>1?atoi(argv[1]):5; if(W>MAX||W<0)return 2;
 for(int w=0;w<=W;w++)for(int ep=0;ep<=1;ep++){
  auto start=std::chrono::steady_clock::now();U N=power19(w)*(ep?10:1);std::array<U,24> pass{};std::unordered_map<U,U> e;
  for(U v=0;v<N;v++){Row r=decode(v,w);int p=ep;int t=0;for(;t<24;t++){if(!step(r,w,t,p))break;++pass[t];p^=(t%4==0);}if(t==24){if(p!=ep)abort();e.emplace(v,encode(r,w));}}
  for(auto a:e)std::cerr<<"EDGE "<<w<<" "<<ep<<" "<<a.first<<" "<<a.second<<"\n";
  std::unordered_set<U> done;U cycles=0,cycleVertices=0,maxcycle=0;
  for(auto a:e){U v=a.first;std::unordered_map<U,U> loc;while(e.count(v)&&!done.count(v)&&!loc.count(v)){loc.emplace(v,loc.size());v=e.at(v);}if(loc.count(v)){U len=loc.size()-loc.at(v);cycles++;cycleVertices+=len;if(len>maxcycle)maxcycle=len;std::cerr<<"CYCLE "<<w<<" "<<ep<<" "<<v<<" "<<len<<"\n";}for(auto b:loc)done.insert(b.first);}
  std::cout<<"{\"w\":"<<w<<",\"ep\":"<<ep<<",\"N\":"<<N<<",\"pass\":[";for(int t=0;t<24;t++){if(t)std::cout<<',';std::cout<<pass[t];}std::cout<<"],\"edges\":"<<e.size()<<",\"cycles\":"<<cycles<<",\"cycleVertices\":"<<cycleVertices<<",\"maxcycle\":"<<maxcycle<<",\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"}"<<std::endl;
 }
}

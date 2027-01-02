#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <cstdlib>
using U=uint64_t;
constexpr int L[12]={1,0,0,1,0,1,0,1,1,0,1,0};
constexpr int MAX=13;
struct Row {std::array<int,MAX> q{}; int d=0;};
U enc(const Row&r,int w){U n=r.d;for(int i=w-1;i>=0;i--)n=n*19+r.q[i];return n;}
Row dec(U n,int w){Row r;for(int i=0;i<w;i++){r.q[i]=n%19;n/=19;}r.d=n;return r;}
// Exact open-prefix relation, unconstrained incoming high carry at its inner cut.
// Shifted growth drops the last column, whose next low digit is unknown.
// No assumption about the unknown suffix, including the real center.
std::unordered_map<U,bool> cache[2][49][MAX+1];
U calls=0;
bool possible(Row r,int n,int t,int p,int T){
 if(n==0||t==T)return true;
 ++calls;
 auto &cmap=cache[p][t][n];U key=enc(r,n);auto it=cmap.find(key);if(it!=cmap.end())return it->second;
 int g=t%4==0,s=p*g,l=L[t%12],h=1-l,z=g?(s?9*(1-l):9*l):-1;
 int A[MAX],B[MAX],c=l;
 for(int i=0;i<n;i++){int x=r.q[i]+c;A[i]=x%10;c=x/10;}
 bool ok=false;
 if(!s||A[0]==z)for(int v=0;v<2&&!ok;v++){
  c=v;for(int i=n-1;i>=0;i--){int x=r.q[i]+c;B[i]=x%10;c=x/10;}
  if(c!=h)continue;
  Row b;
  int m=n-s;
  for(int i=0;i<m;i++)b.q[i]=!g?A[i]+B[i]:!s?A[i]+(i?B[i-1]:z):B[i]+A[i+1];
  ok=possible(b,m,t+1,p^g,T);
 }
 if(cmap.size()<2000000)cmap.emplace(key,ok);return ok;
}
bool step(Row &r,int w,int t,int p){
 int g=t%4==0,s=p*g,l=L[t%12],h=1-l,z=g?(s?9*(1-l):9*l):-1;
 int A[MAX],B[MAX],c=l;
 for(int i=0;i<w;i++){int x=r.q[i]+c;A[i]=x%10;c=x/10;}
 int C=-1;if(p){int x=2*r.d+c;C=x%10;c=x/10;}
 for(int i=w-1;i>=0;i--){int x=r.q[i]+c;B[i]=x%10;c=x/10;}
 if(c!=h)return false;
 if(!g){for(int i=0;i<w;i++)r.q[i]=A[i]+B[i];r.d=p?C:0;}
 else if(!s){for(int i=0;i<w;i++)r.q[i]=A[i]+(i?B[i-1]:z);r.d=w?B[w-1]:z;}
 else {if((w?A[0]:C)!=z)return false;for(int i=0;i<w;i++)r.q[i]=B[i]+(i+1<w?A[i+1]:C);r.d=0;}
 return true;
}
U tested[MAX+1],surv[MAX+1],full,blocks,two;
std::unordered_map<U,U> edges;
void dfs(Row r,int n,int w,int ep,int T){
 if(n==w){for(int d=0;d<(ep?10:1);d++){r.d=d;Row a=r;int p=ep,t=0;++full;for(;t<24;t++){if(!step(a,w,t,p))break;p^=(t%4==0);}if(t==24){++blocks;edges.emplace(enc(r,w),enc(a,w));for(;t<48;t++){if(!step(a,w,t,p))break;p^=(t%4==0);}if(t==48)++two;}}return;}
 for(int q=0;q<19;q++){r.q[n]=q;++tested[n+1];if(possible(r,n+1,0,ep,T)){++surv[n+1];dfs(r,n+1,w,ep,T);}}
}
int main(int argc,char**argv){int w=atoi(argv[1]),ep=atoi(argv[2]),T=argc>3?atoi(argv[3]):24;if(w<1||w>MAX||ep<0||ep>1||T<1||T>48)return 2;dfs(Row{},0,w,ep,T);U cyc=0,maxchain=0;for(auto entry:edges){U v=entry.first;std::unordered_set<U>seen;while(edges.count(v)&&seen.insert(v).second)v=edges.at(v);cyc+=edges.count(v);if(seen.size()>maxchain)maxchain=seen.size();}std::cout<<"w="<<w<<" ep="<<ep<<" T="<<T<<" calls="<<calls<<" full="<<full<<" blocks="<<blocks<<" two="<<two<<" cycleReach="<<cyc<<" maxchain="<<maxchain<<"\n";for(int n=1;n<=w;n++)std::cout<<n<<" "<<tested[n]<<" "<<surv[n]<<"\n";for(auto [v,x]:edges)std::cout<<"EDGE "<<v<<" "<<x<<"\n";}

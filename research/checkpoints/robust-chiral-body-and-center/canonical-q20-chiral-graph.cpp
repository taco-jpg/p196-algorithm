// Exact deterministic canonical interface graph. Native arithmetic, not Lean.
// g++ -O3 -std=c++17 canonical-q20-chiral-graph.cpp -o /tmp/seam
// /tmp/seam 3 1000 ; /tmp/seam 4 1000
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using Row=vector<uint8_t>;
int mod(int i,int p){int r=i%p;return r<0?r+p:r;}
struct Bulk {Row q,lo,hi,L,H;};
Bulk bulk(Row q){int p=q.size();Bulk B{q,Row(p),Row(p),Row(p),Row(p)};int l=0,h=0;
 for(int i=0;i<p;i++)l=(q[i]+l)/10;
 for(int i=p-1;i>=0;i--)h=(q[i]+h)/10;
 int l0=l,h0=h;
 for(int i=0;i<p;i++){B.L[i]=l;int x=q[i]+l;B.lo[i]=x%10;l=x/10;}
 for(int i=p-1;i>=0;i--){int x=q[i]+h;B.hi[i]=x%10;h=x/10;B.H[i]=h;}
 if(l!=l0||h!=h0)abort();return B;
}
Row image(Bulk const&B,int g){int p=B.q.size();Row r(p);for(int i=0;i<p;i++)r[i]=B.lo[i]+B.hi[mod(i-g,p)];return r;}
vector<Bulk> Outer,Inner[3];
void setup(){
 Row w={17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13},o(20);
 for(int i=0;i<20;i++)o[i]=w[mod(i-39,20)];
 for(int t=0;t<24;t++){Outer.push_back(bulk(o));o=image(Outer.back(),t%2==0);}
 if(o!=Outer[0].q)abort();
 for(int t=0;t<16;t++)if(Outer[t].q!=Outer[t+8].q)abort();
 Row body={9,0,18};
 for(int j=0;j<3;j++){Row b(3);for(int i=0;i<3;i++)b[i]=body[(i+j)%3];
  for(int t=0;t<24;t++){Inner[j].push_back(bulk(b));b=image(Inner[j].back(),t%2==0);}
  if(b!=Inner[j][0].q)abort();
 }
}
int at(Row const&v,int i){return v[mod(i,v.size())];}
struct Small {int a,n;array<uint8_t,32> q;};
Small small_step(Small const&s,int t,int rot){
 auto &A=Outer[t%24],&B=Inner[rot][t%24],&NA=Outer[(t+1)%24],&NB=Inner[rot][(t+1)%24];
 int g=t%2==0,start=s.a-3,n=s.n+6,end=start+n;
 array<int,40> q{},lo{},hi{},r{};
 int l=at(A.L,start),h=at(B.H,end);
 for(int j=0;j<n;j++){int i=start+j;q[j]=i<s.a?at(A.q,i):i>=s.a+s.n?at(B.q,i):s.q[i-s.a];}
 for(int j=0;j<n;j++){int x=q[j]+l;lo[j]=x%10;l=x/10;}
 for(int j=n-1;j>=0;j--){int x=q[j]+h;hi[j]=x%10;h=x/10;}
 for(int j=0;j<n;j++)r[j]=lo[j]+(g?(j?hi[j-1]:at(A.hi,start-1)):hi[j]);
 if(r[0]!=at(NA.q,start)||r[n-1]!=at(NB.q,end-1))abort();
 int a=0,b=n;
 while(a<n&&r[a]==at(NA.q,start+a))a++;
 while(b>0&&r[b-1]==at(NB.q,start+b-1))b--;
 if(a==n){int i=end;while(at(NA.q,i)==at(NB.q,i))i++;return {i,0,{}};}
 b=max(a,b);Small z{start+a,b-a,{}};
 for(int j=a;j<b;j++)z.q[j-a]=r[j];return z;
}
uint64_t id(Small const&s,int t,int rot){
 int j=0;auto &B=Inner[rot][t%24];auto &C=Inner[0][t%8];
 for(;j<3;j++)if(at(B.q,s.a)==C.q[j]&&at(B.q,s.a+1)==C.q[(j+1)%3])break;
 if(j==3)abort();uint64_t x=1;
 for(int i=0;i<s.n;i++)x=19*x+s.q[i];
 return x*480+(t%8)*60+mod(s.a,20)*3+j;
}
int main(int argc,char**argv){
 setup();int W=argc>1?atoi(argv[1]):4,maxT=argc>2?atoi(argv[2]):1000;
 if(W<0||W>5){cerr<<"Use 0<=W<=5 for this implementation.\n";return 1;}
 uint64_t p=1;for(int i=0;i<W;i++)p*=19;
 uint64_t maxid=(2*p)*480;vector<bool> dead(maxid);
 long long seeds=0,visits=0,cycles=0,escape=0,uncapped=0;Small s{};
 for(int r=0;r<3;r++)for(int a=0;a<20;a++)for(int n=0;n<=W;n++){
  uint64_t total=1;for(int i=0;i<n;i++)total*=19;
  for(uint64_t v=0;v<total;v++){
   s={a,n,{}};uint64_t x=v;
   for(int i=n-1;i>=0;i--){s.q[i]=x%19;x/=19;}
   if(n&&(s.q[0]==at(Outer[0].q,a)||s.q[n-1]==at(Inner[r][0].q,a+n-1)))continue;
   if(!n&&at(Outer[0].q,a)==at(Inner[r][0].q,a))continue;
   seeds++;auto z=s;vector<tuple<uint64_t,int,int>> path;bool known=false;
   for(int t=0;t<=maxT;t++){
    if(z.n>W){escape++;known=true;break;}
    auto k=id(z,t,r);if(k>=maxid)abort();
    if(dead[k]){known=true;break;}
    visits++;
    auto it=find_if(path.begin(),path.end(),[&](auto v){return get<0>(v)==k;});
    if(it!=path.end()){
     int T=t-get<1>(*it),d=z.a-get<2>(*it);cycles++;
     cout<<"cycle T="<<T<<" d="<<d<<" W="<<z.n<<" rot="<<r<<" t="<<t<<" a="<<z.a<<endl;
     if(d>=0&&4*d<=T){
      cout<<"NONDEPLETING collar=";for(int i=0;i<z.n;i++)cout<<int(z.q[i])<<',';cout<<endl;return 0;
     }
     known=true;break;
    }
    path.emplace_back(k,t,z.a);z=small_step(z,t,r);
   }
   if(known)for(auto [k,t,b]:path)dead[k]=true;else uncapped++;
  }
 }
 cout<<"seeds="<<seeds<<" visits="<<visits<<" cycles="<<cycles
     <<" width_exits="<<escape<<" capped_paths="<<uncapped<<endl;
}

// Strict-GF exact temporal endpoint quotient, two successive macros jointly.
// States remember true center and both complete physical start/end port ledgers.
// Unlike separate one-macro quotient edges, an edge here shares the entire intermediate body.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct P{int l,h,d,L,H;};
int pid(P p){return (((2*p.l+p.h)*10+p.d)*2+p.L)*2+p.H;}
P port(int n){return {n/80,n/40%2,n/4%10,n/2%2,n%2};}
struct E{int q,z,p;};
vector<E> edges(int i){auto [l,h,d,L,H]=port(i);vector<E>r;for(int q=0;q<19;q++)for(int hh=0;hh<2;hh++)if((q+hh)/10==h){int y=(q+l)%10+d;for(int HH=0;HH<2;HH++)if((y+HH)/10==H){int z=(y+L)%10+(y+HH)%10;r.push_back({q,z,pid({(q+l)/10,hh,(q+hh)%10,(y+L)/10,HH})});}}return r;}
struct Head{int g,l,d;array<int,3> out;};
Head head(array<int,3>a,int h){int l=0;array<int,3>L,R,z;for(int i=0;i<3;i++){int t=a[i]+l;L[i]=t%10;l=t/10;}for(int i=2;i>=0;i--){int t=a[i]+h;R[i]=t%10;h=t/10;}for(int i=0;i<3;i++)z[i]=L[i]+(h?(i?R[i-1]:1):R[i]);return {h,l,R[2],z};}
struct End{int c,x;}; // x = -1 no newborn; c=0 even, 1..10 odd center digit c-1
End terminal(int id,int c){auto [l,h,d,L,H]=port(id);if(!c){if(l!=h||(2*d+L)/10!=H)return {-1,-1};return {(2*d+L)%10+1,-1};}int x=2*(c-1)+l;if(x/10!=h)return {-1,-1};int y=x%10+d,LL=(y+L)/10;if((y+LL)/10!=H)return {-1,-1};return {0,(y+L)%10+(y+LL)%10};}
int sid(int phase,int start,int end,int c){return (((phase*4+start)*160+end)*11+c);}
constexpr int N=4*4*160*11;
int main(int argc,char**argv){int mod=argc>1&&atoi(argv[1])?9:1;array<array<int,3>,4>G={{{17,5,0},{17,6,11},{17,8,17},{17,13,14}}},F={{{8,13,5},{8,14,8},{8,16,16},{8,12,9}}};int cap[4][4],escape[4][4],mass[4];for(int p=0;p<4;p++){mass[p]=(G[p][0]+G[p][1]+G[p][2])%mod;for(int s=0;s<4;s++){int h=s/2,H=s%2;auto g=head(G[p],h),f=head(g.out,H);assert(g.g==1&&g.out==F[p]&&f.g==0);cap[p][s]=pid({g.l,h,g.d,f.l,H});escape[p][s]=f.out!=G[(p+1)%4];}}
 array<vector<E>,160> es;array<array<vector<E>,19>,160> in;for(int i=0;i<160;i++){es[i]=edges(i);for(auto e:es[i])in[i][e.q].push_back(e);}
 vector<uint8_t> valid(N),bad(N);vector<vector<int>> inv(N);int nv=0;
 // First determine exactly realizable macro classes, including all genuine center outcomes.
 for(int p=0;p<4;p++)for(int s=0;s<4;s++){vector<uint8_t>seen(160*mod);vector<int>q;
  for(auto e:es[cap[p][s]]){int w=e.p*mod+e.q%mod;if(!seen[w]){seen[w]=1;q.push_back(w);}}
  for(size_t ix=0;ix<q.size();ix++){int v=q[ix],a=v/mod,r=v%mod;for(int c=0;c<11;c++)if((mass[p]+r+(c?c-1:0))%mod==0&&terminal(a,c).c>=0){int k=sid(p,s,a,c);if(!valid[k]){valid[k]=1;nv++;bad[k]=escape[p][s];}}
   for(auto e:es[a]){int w=e.p*mod+(r+e.q)%mod;if(!seen[w]){seen[w]=1;q.push_back(w);}}}}
 // A valid strict macro shares its entire output with the next macro input.
 // Explore the finite product of two exact transducers on arbitrary nonempty words.
 for(int p=0;p<4;p++)for(int s=0;s<4;s++)if(!escape[p][s])for(int t=0;t<4;t++){int pp=(p+1)%4;vector<uint8_t>seen(160*160*mod);vector<int>q;auto add=[&](int a,int b,int r){int w=(a*160+b)*mod+r;if(!seen[w]){seen[w]=1;q.push_back(w);}};
  for(auto e:es[cap[p][s]])for(auto f:in[cap[pp][t]][e.z])add(e.p,f.p,e.q%mod);
  uint64_t nedge=0;for(size_t ix=0;ix<q.size();ix++){int v=q[ix],r=v%mod,a=v/mod/160,b=v/mod%160;for(int c=0;c<11;c++)if((mass[p]+r+(c?c-1:0))%mod==0){auto ae=terminal(a,c);if(ae.c<0)continue;int old=sid(p,s,a,c);assert(valid[old]);auto check=[&](int b2){auto be=terminal(b2,ae.c);if(be.c<0)return;int next=sid(pp,t,b2,ae.c);assert(valid[next]);inv[next].push_back(old);nedge++;};if(ae.x<0)check(b);else for(auto f:in[b][ae.x])check(f.p);}
   for(auto e:es[a])for(auto f:in[b][e.z])add(e.p,f.p,(r+e.q)%mod);}
  printf("phase=%d s=%d t=%d pathstates=%zu terminal_edges=%llu\n",p,s,t,q.size(),(unsigned long long)nedge);fflush(stdout);
 }
 uint64_t ec=0;for(auto&v:inv){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());ec+=v.size();}printf("mod=%d valid=%d edges=%llu\n",mod,nv,(unsigned long long)ec);vector<int>q;for(int i=0;i<N;i++)if(bad[i])q.push_back(i);size_t end=q.size(),depth=0;printf("initial_escape=%zu\n",end);for(size_t ix=0;ix<q.size();ix++){for(int w:inv[q[ix]])if(!bad[w]){bad[w]=1;q.push_back(w);}if(ix+1==end){depth++;end=q.size();printf("depth=%zu eliminated=%zu\n",depth,end);}}
 printf("survivors=%d\n",nv-int(q.size()));for(int i=0,n=0;i<N&&n<40;i++)if(valid[i]&&!bad[i]){printf("survivor phase=%d start=%d end=%d c=%d\n",i/11/160/4,i/11/160%4,i/11%160,i%11);n++;}
}

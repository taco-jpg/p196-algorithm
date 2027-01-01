// Adversarial head/center suffix safety game, ordinary decimal reverse-and-add.
// Build: g++ -O3 -std=c++17 head_center_game_exact_bad.cpp -o game
// Run: ./game K H (K terminal pairs, H head pairs).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int K, P, H; vector<uint8_t> live;
int f(int q,int c){return (q+c)/10;}
int idx(int head,int center,int word){return (head*11+center)*P+word;}
// center=0..9 for odd width, 10 for even width. q[0] is outermost retained pair.
struct Local {int a[8], b[8], ac; int fw, gc, ow, gt; bool fs, gs;};
Local local(int word,int c,int ell){
  int q[8],l[9],h[9];Local z{};
  for(int j=K-1;j>=0;--j){q[j]=word%19;word/=19;}
  l[0]=ell;for(int j=0;j<K;++j){z.a[j]=(q[j]+l[j])%10;l[j+1]=f(q[j],l[j]);}
  if(c==10){h[K]=l[K];z.ac=10;}else{h[K]=f(2*c,l[K]);z.ac=(2*c+l[K])%10;}
  for(int j=K-1;j>=0;--j){z.b[j]=(q[j]+h[j+1])%10;h[j]=f(q[j],h[j+1]);}
  for(int j=0;j<K;++j){z.fw=19*z.fw+z.a[j]+z.b[j];z.fs|=z.a[j]!=z.b[j];}
  if(c==10){z.gc=z.b[K-1];for(int j=1;j<K;++j){z.gt=19*z.gt+z.a[j]+z.b[j-1];z.gs|=z.a[j]!=z.b[j-1];}}
  else {z.gc=10;for(int j=1;j<K;++j){z.ow=19*z.ow+z.a[j]+z.b[j-1];z.gs|=z.a[j]!=z.b[j-1];}z.ow=19*z.ow+z.ac+z.b[K-1];z.gs|=z.ac!=z.b[K-1];}
  return z;
}
struct Head {int nh,g;bool hs;};
vector<array<Head,2>> heads;
vector<uint8_t> hm,sm;
vector<array<Local,2>> ls;
void precompute(int Q){heads.resize(Q);hm.resize(Q);ls.resize(11*P);sm.resize(11*P);
 for(int c=0;c<=10;++c)for(int w=0;w<P;++w){int i=c*P+w;bool F=c!=10&&c>=5,G=c!=10&&c!=0;for(int t=w,j=0;j<K;++j,t/=19){int q=t%19;F|=q>=10;G|=q!=0&&q!=11;}sm[i]=F+2*G;for(int l=0;l<2;++l)ls[i][l]=local(w,c,l);}
 for(int head=0;head<Q;++head){
 int q[8], l[9], h[9], a[8],b[8], tmp=head;
 for(int j=H-1;j>=1;--j){q[j]=tmp%19;tmp/=19;}q[0]=tmp+1;
 l[0]=0;for(int j=0;j<H;++j){a[j]=(q[j]+l[j])%10;l[j+1]=f(q[j],l[j]);}
 bool F=false,G=false;for(int j=0;j<H;++j){F|=q[j]>=10;G|=q[j]!=0&&q[j]!=11;}hm[head]=F+2*G;
 for(int e=0;e<=1;++e){
  h[H]=e;for(int j=H-1;j>=0;--j){b[j]=(q[j]+h[j+1])%10;h[j]=f(q[j],h[j+1]);}
  int g=h[0],nh=(a[0]+(g?1:b[0]))-1;
  bool hs=a[0]!=(g?1:b[0]);
  for(int j=1;j<H;++j){int bb=g?b[j-1]:b[j];nh=19*nh+a[j]+bb;hs|=(a[j]!=bb);}
  heads[head][e]={nh,g,hs};
 }
 }
}
bool keep(int head,int c,int word){int si=c*P+word;int flags=hm[head]|sm[si];bool forceF=flags&1,forceG=flags&2;
 for(int e=0;e<2;++e){auto [nh,g,hs]=heads[head][e];
  for(int ell=0;ell<=1;++ell){
   const Local&z=ls[si][ell];
   if(!g){if(!(forceF||e||ell||hs||z.fs)||!live[idx(nh,z.ac,z.fw)])return false;}
   else if(c!=10){if(!(forceG||hs||z.gs)||!live[idx(nh,10,z.ow)])return false;}
   else for(int bb=0;bb<10;++bb){if(!(forceG||hs||z.gs||z.a[0]!=bb)||!live[idx(nh,z.gc,(z.a[0]+bb)*(P/19)+z.gt)])return false;}
  }
 }
 return true;
}
int main(int argc,char**argv){K=argc>1?atoi(argv[1]):3;assert(K>=1&&K<=6);H=argc>2?atoi(argv[2]):2;assert(H>=1&&H<=5);assert(H+K<=6);int Q=18;for(int j=1;j<H;++j)Q*=19;P=1;for(int j=0;j<K;++j)P*=19;size_t N=size_t(Q)*11*P;live.assign(N,1);precompute(Q);size_t count=N;printf("K=%d H=%d states=%zu\n",K,H,N);fflush(stdout);
 for(int round=1;;++round){size_t removed=0;for(int q=0;q<Q;++q)for(int c=0;c<=10;++c)for(int w=0;w<P;++w){int i=idx(q,c,w);if(live[i]&&!keep(q,c,w)){live[i]=0;++removed;}}
 count-=removed;printf("round %d removed %zu live %zu\n",round,removed,count);fflush(stdout);if(!removed||!count)break;}
 for(int q=0;q<Q;++q)for(int c=0;c<=10;++c)for(int w=0;w<P;++w)if(live[idx(q,c,w)]){printf("candidate %d %d %d\n",q,c,w);return 0;}
}

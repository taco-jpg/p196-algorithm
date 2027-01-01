// Strict GF, only outer sum 17 fixed; all other prefix coefficients may vary.
// Exact macro quotient by body support and first/last non-nine resets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
int pow19(int n){int v=1;while(n--)v*=19;return v;}
vector<int> dec(int n,int k){vector<int>a(k);while(k){a[--k]=n%19;n/=19;}return a;}
int enc(const vector<int>&a){int n=0;for(int q:a)n=n*19+q;return n;}
int cat(int q){return q==0?1:q==11?2:q<9?4:q==9?8:16;}
int reset(int q){return q<9?1:q>9?2:0;}
struct M{int mask,first,last;bool operator<(const M&b)const{return array<int,3>{mask,first,last}<array<int,3>{b.mask,b.first,b.last};}};
struct P{int l,h,d,L,H;};
int pid(P p){return (((2*p.l+p.h)*10+p.d)*2+p.L)*2+p.H;}
P port(int n){return {n/80,n/40%2,n/4%10,n/2%2,n%2};}
struct E{int q,z,p;};
vector<E> edges(int i){auto [l,h,d,L,H]=port(i);vector<E>r;for(int q=0;q<19;q++)for(int hh=0;hh<2;hh++)if((q+hh)/10==h){int y=(q+l)%10+d;for(int HH=0;HH<2;HH++)if((y+HH)/10==H){int z=(y+L)%10+(y+HH)%10;r.push_back({q,z,pid({(q+l)/10,hh,(q+hh)%10,(y+L)/10,HH})});}}return r;}
struct Head{int g,l,d;vector<int> out;};
Head head(const vector<int>&a,int h){int l=0,k=a.size();vector<int>L(k),R(k),z(k);for(int i=0;i<k;i++){int t=a[i]+l;L[i]=t%10;l=t/10;}for(int i=k-1;i>=0;i--){int t=a[i]+h;R[i]=t%10;h=t/10;}for(int i=0;i<k;i++)z[i]=L[i]+(h?(i?R[i-1]:1):R[i]);return {h,l,R.back(),z};}
struct H{int old,port;};
int main(int argc,char**argv){int k=argc>1?atoi(argv[1]):2;int mod=argc>2&&atoi(argv[2])?9:1;int Pn=pow19(k-1),off=17*Pn;
 vector<M>ms={{0,0,0}};map<M,int>ids;ids[ms[0]]=0;vector<array<int,19>>tr;for(size_t i=0;i<ms.size();i++){M a=ms[i];array<int,19>row;for(int q=0;q<19;q++){int r=reset(q);M b={a.mask|cat(q),a.first?a.first:r,r?r:a.last};auto [it,added]=ids.emplace(b,ms.size());if(added)ms.push_back(b);row[q]=it->second;}tr.push_back(row);}
 int N=ms.size(),T=11*(N-1),states=Pn*T;printf("prefix=%d mod=%d monoid=%d states=%d\n",k,mod,N,states);fflush(stdout);
 vector<uint8_t>feasible(N*mod);vector<int>work={0};feasible[0]=1;for(size_t i=0;i<work.size();i++){int v=work[i];for(int q=0;q<19;q++){int w=tr[v/mod][q]*mod+(v%mod+q)%mod;if(!feasible[w]){feasible[w]=1;work.push_back(w);}}}
 vector<vector<H>>hinv(Pn);vector<vector<int>>esc(Pn);vector<int>mass(Pn);set<int>starts;
 for(int p=0;p<Pn;p++){auto a=dec(off+p,k);for(int x:a)mass[p]=(mass[p]+x)%mod;for(int h=0;h<2;h++)for(int H=0;H<2;H++){auto g=head(a,h),f=head(g.out,H);assert(g.g==1&&g.out[0]==8&&f.g==0);int start=pid({g.l,h,g.d,f.l,H});starts.insert(start);if(f.out[0]!=17){esc[p].push_back(start);}else{int o=enc(f.out)-off;assert(o>=0&&o<Pn);hinv[o].push_back({p,start});}}}
 array<vector<E>,160>es;for(int i=0;i<160;i++)es[i]=edges(i);
 vector<vector<vector<int>>>tinv(160);vector<vector<uint8_t>>fitt(160);uint64_t total=0;
 for(int start:starts){tinv[start].resize(T*mod);fitt[start].resize(T*mod);vector<uint8_t>seen(160*N*N*mod);vector<int>q={start*N*N*mod};seen[q[0]]=1;
  for(size_t ix=0;ix<q.size();ix++){int v=q[ix],r=v%mod;v/=mod;int id=v/(N*N),a=(v/N)%N,b=v%N;auto [l,h,d,L,H]=port(id);
   if(a)for(int c=0;c<11;c++){int outb=b,cd=0;if(!c){if(l!=h||(2*d+L)/10!=H)continue;cd=(2*d+L)%10+1;}else{int x=2*(c-1)+l;if(x/10!=h)continue;int y=x%10+d,LL=(y+L)/10;if((y+LL)/10!=H)continue;outb=tr[b][(y+L)%10+(y+LL)%10];}int in=(a-1)*11+c,out=(outb-1)*11+cd,hm=(2*mod+18-r-(c?c-1:0))%mod;fitt[start][in*mod+hm]=1;tinv[start][out*mod+hm].push_back(in);}
   for(auto e:es[id]){int u=((e.p*N+tr[a][e.q])*N+tr[b][e.z])*mod+(r+e.q)%mod;if(!seen[u]){seen[u]=1;q.push_back(u);}}}
  uint64_t rel=0;for(auto &v:tinv[start]){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());rel+=v.size();}total+=rel;printf("port=%d states=%zu relation=%llu\n",start,q.size(),(unsigned long long)rel);fflush(stdout);
 }
 vector<uint8_t>bad(states),valid(states);int nv=0;vector<int>q;for(int p=0;p<Pn;p++)for(int t=0;t<T;t++){int c=t%11,rem=(2*mod+18-mass[p]-(c?c-1:0))%mod,i=p*T+t;if(!feasible[(t/11+1)*mod+rem])continue;valid[i]=1;nv++;for(int s:esc[p])if(fitt[s][t*mod+mass[p]]){bad[i]=1;q.push_back(i);break;}}
 size_t end=q.size(),depth=0;printf("valid=%d total_port_relations=%llu initial_escape=%zu\n",nv,(unsigned long long)total,end);fflush(stdout);for(size_t ix=0;ix<q.size();ix++){int v=q[ix],p=v/T,t=v%T;for(auto h:hinv[p])for(int u:tinv[h.port][t*mod+mass[h.old]]){int w=h.old*T+u;assert(valid[w]);if(!bad[w]){bad[w]=1;q.push_back(w);}}if(ix+1==end){depth++;end=q.size();printf("depth=%zu eliminated=%zu\n",depth,end);fflush(stdout);}}
 printf("survivors=%d\n",nv-int(q.size()));for(int i=0,n=0;i<states&&n<40;i++)if(valid[i]&&!bad[i]){int t=i%T;auto m=ms[t/11+1];printf("survivor head=%d mask=%d first=%d last=%d c=%d\n",i/T+off,m.mask,m.first,m.last,t%11);n++;}
}

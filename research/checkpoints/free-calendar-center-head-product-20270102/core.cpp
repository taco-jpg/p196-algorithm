#include <bits/stdc++.h>
using namespace std; using I=uint32_t; const I NIL=UINT32_MAX; const int M=12;
struct Row{int w,p,d;array<int,M> a{};};
vector<I> off[2]; vector<I> pow19{1}; I N;int W;
I encode(Row r){I k=r.d;for(int j=r.w-1;j>=0;j--)k=k*19+r.a[j];return off[r.p][r.w]+k;}
Row decode(I i,int p,int w){Row r{w,p,0};I k=i-off[p][w];for(int j=0;j<w;j++){r.a[j]=k%19;k/=19;}r.d=k;return r;}
int step(Row r,int g,Row &out){if(!r.w&&!r.p)return -1;int b=(r.w?r.a[0]:2*r.d)<9;int q[2*M+1],D[2*M+2],n=2*r.w+r.p;for(int i=0;i<r.w;i++)q[i]=q[n-1-i]=r.a[i];if(r.p)q[r.w]=2*r.d;int c=b;for(int i=0;i<n;i++){int x=q[i]+c;D[i]=x%10;c=x/10;}if(c!=1-b)return -1;if(g)D[n++]=9*b;int z=0;while(z<n/2&&D[z]+D[n-1-z]==9)z++;out=Row{n/2-z,n%2,0};if(out.w>W||(!out.w&&!out.p))return -1;for(int i=0;i<out.w;i++)out.a[i]=D[i+z]+D[n-1-i-z];if(out.p)out.d=D[n/2];return z;}
int main(int argc,char**argv){W=atoi(argv[1]);for(int i=1;i<=W;i++)pow19.push_back(19*pow19.back());N=0;for(int p=0;p<2;p++)for(int w=0;w<=W;w++){off[p].push_back(N);N+=pow19[w]*(p?10:1);}vector<array<I,2>> adj(N,{NIL,NIL});vector<int> indeg(N),outdeg(N);vector<uint8_t> live(N,0);uint64_t roots=0,edges=0;for(int p=0;p<2;p++)for(int w=0;w<=W;w++)for(I i=off[p][w];i<off[p][w]+pow19[w]*(p?10:1);i++){Row r=decode(i,p,w);if((!w&&!p)||(w&&r.a[0]==9))continue;live[i]=1;roots++;for(int g=0;g<2;g++){Row t;int z=step(r,g,t);if(z<0)continue;I j=encode(t);adj[i][g]=j;indeg[j]++;outdeg[i]++;edges++;}}
queue<I> todo;for(I i=0;i<N;i++)if(live[i]&&!indeg[i])todo.push(i);while(!todo.empty()){I i=todo.front();todo.pop();if(!live[i])continue;live[i]=0;for(I j:adj[i])if(j!=NIL&&live[j]&&!--indeg[j])todo.push(j);}
vector<I> ids;vector<int> idx(N,-1);for(I i=0;i<N;i++)if(live[i]){idx[i]=ids.size();ids.push_back(i);}cerr<<"roots "<<roots<<" edges "<<edges<<" indeg_core "<<ids.size()<<"\n";
for(int p=0;p<2;p++)for(int w=0;w<=W;w++)for(I i=off[p][w];i<off[p][w]+pow19[w]*(p?10:1);i++)if(live[i]){Row r=decode(i,p,w);cout<<idx[i]<<" "<<((w?r.a[0]:2*r.d)<9)<<" "<<p<<" "<<w<<" "<<r.d<<" "<<(adj[i][0]==NIL?-1:idx[adj[i][0]])<<" "<<(adj[i][1]==NIL?-1:idx[adj[i][1]]);for(int j=0;j<w;j++)cout<<" "<<r.a[j];cout<<"\n";}}

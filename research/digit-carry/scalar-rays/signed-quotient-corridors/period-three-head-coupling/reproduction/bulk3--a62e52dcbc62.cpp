#include <cstdio>
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <queue>
using namespace std;
using A=array<int,3>;
int mod(int i){return (i+3)%3;}
// incoming carry at each site, direction +1 or -1
vector<A> scans(A s,int dir){vector<A> out;for(int b=0;b<2;b++){A c{};int z=b,i=0;for(int t=0;t<3;t++,i=mod(i+dir)){c[i]=z;z=(s[i]+z)/10;}if(z==b)out.push_back(c);}return out;}
int enc(A x,A y){int a=0;for(int i=2;i>=0;i--)a=a*100+x[i]*10+y[i];return a;}
void dec(int a,A&x,A&y){for(int i=0;i<3;i++){y[i]=a%10;a/=10;x[i]=a%10;a/=10;}}
bool constant(A x,A y){return x[0]==x[1]&&x[1]==x[2]&&y[0]==y[1]&&y[1]==y[2];}
struct Edge{int dst,g,charge;};
int main(){const int N=1000000;vector<vector<Edge>> e(N);vector<vector<int>> rev(N);vector<int> indeg(N),outdeg(N);long long checked=0,good=0,edges=0,toConstant=0;int active=0;
for(int a=0;a<N;a++){A x,y,s,t,q;dec(a,x,y);if(constant(x,y))continue;for(int i=0;i<3;i++){s[i]=x[i]+x[mod(i-1)];t[i]=y[i]+y[mod(i+1)];q[i]=x[i]+y[i];}
for(A l:scans(s,1))for(A h:scans(t,-1)){A p,r;for(int i=0;i<3;i++){p[i]=q[i]+h[mod(i-1)]-h[mod(i-2)];r[i]=q[i]+l[mod(i+1)]-l[mod(i+2)];if(p[i]<0||r[i]<0||p[i]>18||r[i]>18){cerr<<"invalid digit";return 1;}}
for(A u:scans(p,1))for(A v:scans(r,-1)){checked++;bool ok=true;int charge=0;A X,Y;for(int i=0;i<3;i++){if(u[i]+v[mod(i-1)]<l[mod(i+1)]+h[mod(i-2)])ok=false;charge+=l[i]+h[i];X[i]=p[i]+u[i]-10*u[mod(i+1)];Y[i]=r[i]+v[i]-10*v[mod(i-1)];}if(!ok)continue;good++;for(int g=0;g<2;g++){A Z;for(int i=0;i<3;i++)Z[i]=Y[mod(i-g)];if(constant(X,Z)){toConstant++;continue;}e[a].push_back({enc(X,Z),g,charge});}}}
sort(e[a].begin(),e[a].end(),[](Edge a,Edge b){return array<int,3>{a.dst,a.g,a.charge}<array<int,3>{b.dst,b.g,b.charge};});e[a].erase(unique(e[a].begin(),e[a].end(),[](Edge a,Edge b){return a.dst==b.dst&&a.g==b.g&&a.charge==b.charge;}),e[a].end());if(!e[a].empty())active++;for(auto v:e[a]){rev[v.dst].push_back(a);indeg[v.dst]++;outdeg[a]++;edges++;}}
cout<<"checked "<<checked<<" good "<<good<<" edges "<<edges<<" active "<<active<<" toConstant "<<toConstant<<endl;
vector<char> alive(N,1);queue<int> Q;for(int i=0;i<N;i++)if(!indeg[i]||!outdeg[i]){alive[i]=0;Q.push(i);}while(!Q.empty()){int a=Q.front();Q.pop();for(auto v:e[a])if(alive[v.dst]&&!--indeg[v.dst]){alive[v.dst]=0;Q.push(v.dst);}for(int v:rev[a])if(alive[v]&&!--outdeg[v]){alive[v]=0;Q.push(v);}}
int n=0,m=0;for(int a=0;a<N;a++)if(alive[a]){n++;for(auto v:e[a])if(alive[v.dst])m++;}cout<<"core "<<n<<" "<<m<<endl;
{FILE* f=fopen("core3.txt","w");for(int a=0;a<N;a++)if(alive[a])fprintf(f,"%d\n",a);fclose(f);}
// SCC on trimmed graph
vector<char> vis(N); vector<int> order,comp(N,-1);
auto dfs=[&](auto&& self,int a)->void{vis[a]=1;for(auto v:e[a])if(alive[v.dst]&&!vis[v.dst])self(self,v.dst);order.push_back(a);};
for(int a=0;a<N;a++)if(alive[a]&&!vis[a])dfs(dfs,a);
auto rdfs=[&](auto&& self,int a,int c)->void{comp[a]=c;for(int v:rev[a])if(alive[v]&&comp[v]<0)self(self,v,c);};
int nc=0;for(auto it=order.rbegin();it!=order.rend();it++)if(comp[*it]<0)rdfs(rdfs,*it,nc++);
vector<int> sz(nc),growth(nc),charge(nc),cyclic(nc),internal(nc),minid(nc,N);for(int a=0;a<N;a++)if(alive[a]){int c=comp[a];sz[c]++;minid[c]=min(minid[c],a);for(auto v:e[a])if(comp[v.dst]==c){internal[c]++;growth[c]+=v.g;charge[c]+=(v.charge>0);if(v.dst==a)cyclic[c]=1;}}
int nr=0,ng=0,ngc=0;for(int c=0;c<nc;c++)if(sz[c]>1||cyclic[c]){nr++;if(growth[c])ng++;if(growth[c]&&charge[c])ngc++;cout<<"scc "<<minid[c]<<" "<<sz[c]<<" "<<internal[c]<<" G "<<growth[c]<<" C "<<charge[c]<<endl;}cout<<"sccs "<<nc<<" recurrent "<<nr<<" growth "<<ng<<" growth+charge "<<ngc<<endl;
// Product with exact necessary head/units transition of actual N=11K.
vector<int> ids,idx(N,-1);for(int a=0;a<N;a++)if(alive[a]){idx[a]=ids.size();ids.push_back(a);}
int V=ids.size()*90;vector<vector<int>> pe(V),pr(V);vector<int> pi(V),po(V);long long E=0;
for(int j=0;j<(int)ids.size();j++)for(int h=1;h<=9;h++)for(int t=0;t<=9;t++){
 int a=j*90+(h-1)*10+t;for(auto z:e[ids[j]])if(alive[z.dst])for(int c=0;c<=1;c++){
 int s=h+t+c,g=s>=10;if(g!=z.g)continue;int H=g?1:s,T=(h+t)%10;int b=idx[z.dst]*90+(H-1)*10+T;pe[a].push_back(b);pr[b].push_back(a);pi[b]++;po[a]++;E++;}}
vector<char> pa(V,1);for(int i=0;i<V;i++)if(!pi[i]||!po[i]){pa[i]=0;Q.push(i);}while(!Q.empty()){int a=Q.front();Q.pop();for(int b:pe[a])if(pa[b]&&!--pi[b]){pa[b]=0;Q.push(b);}for(int b:pr[a])if(pa[b]&&!--po[b]){pa[b]=0;Q.push(b);}}
int pv=0,pn=0;long long ped=0;vector<int> projected;for(int j=0;j<(int)ids.size();j++){bool any=false;for(int h=0;h<90;h++){int a=j*90+h;if(pa[a]){any=true;pv++;for(int b:pe[a])if(pa[b])ped++;}}if(any){pn++;projected.push_back(ids[j]);}}
cout<<"product "<<V<<" "<<E<<" trimmed "<<pv<<" "<<ped<<" projected "<<pn<<endl;
vector<char> pvis(V);vector<int> por,pc(V,-1);auto pd=[&](auto&&self,int a)->void{pvis[a]=1;for(int b:pe[a])if(pa[b]&&!pvis[b])self(self,b);por.push_back(a);};for(int a=0;a<V;a++)if(pa[a]&&!pvis[a])pd(pd,a);
auto pdr=[&](auto&&self,int a,int c)->void{pc[a]=c;for(int b:pr[a])if(pa[b]&&pc[b]<0)self(self,b,c);};int pcs=0;for(auto it=por.rbegin();it!=por.rend();it++)if(pc[*it]<0)pdr(pdr,*it,pcs++);
vector<int> psz(pcs),pg(pcs),pcyc(pcs);for(int a=0;a<V;a++)if(pa[a]){psz[pc[a]]++;for(int b:pe[a])if(pc[b]==pc[a]){if(b==a)pcyc[pc[a]]=1; // growth is uniquely determined by the units/leading sum, except when sum=9; distinguish via actual matching edge
 int h=(a%90)/10+1,t=a%10,H=(b%90)/10+1;if(H==1&&h+t>=9)pg[pc[a]]++;}}
int pnr=0,png=0;vector<char> pp(N);for(int c=0;c<pcs;c++)if(psz[c]>1||pcyc[c]){pnr++;if(pg[c])png++;}for(int a=0;a<V;a++)if(pa[a]&&pg[pc[a]])pp[ids[a/90]]=1;int pproj=count(pp.begin(),pp.end(),1);cout<<"product sccs "<<pcs<<" recurrent "<<pnr<<" growth "<<png<<" growth projection "<<pproj<<endl;
FILE* pf=fopen("growth3.txt","w");for(int a=0;a<N;a++)if(pp[a])fprintf(pf,"%d\n",a);fclose(pf);
// print entire core if small
if(n<1000)for(int a=0;a<N;a++)if(alive[a]){cout<<a<<":";for(auto v:e[a])if(alive[v.dst])cout<<" "<<v.dst<<","<<v.g<<","<<v.charge;cout<<endl;}
// longest path if core empty
if(n==0){vector<int> deg(N),dp(N);for(int a=0;a<N;a++)for(auto v:e[a])deg[v.dst]++;for(int a=0;a<N;a++)if(!deg[a])Q.push(a);int longest=0;while(!Q.empty()){int a=Q.front();Q.pop();for(auto v:e[a]){dp[v.dst]=max(dp[v.dst],dp[a]+1);longest=max(longest,dp[v.dst]);if(!--deg[v.dst])Q.push(v.dst);}}cout<<"longest "<<longest<<endl;}
}

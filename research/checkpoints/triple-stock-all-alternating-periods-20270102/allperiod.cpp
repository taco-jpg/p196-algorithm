#include <bits/stdc++.h>
using namespace std;
struct S{uint64_t bits,v;bool operator==(const S&o)const{return bits==o.bits&&v==o.v;}};
struct Hash{size_t operator()(S s)const{return s.bits*0x9e3779b97f4a7c15ULL ^ (s.v*0xd6e8feb86659fd93ULL);}};
int T; int L(S s,int t){return (s.bits>>t)&1;} int H(S s,int t){return (s.bits>>(T+t))&1;} int V(S s,int t){return (s.v>>(2*t))&15;}
S add(S s,int t,int l,int h,int v){s.bits|=(uint64_t)l<<t;s.bits|=(uint64_t)h<<(T+t);if(!(t&1))s.v|=(uint64_t)v<<(2*t);return s;}
S root(){S s{};for(int t=0;t<T;t++)s=add(s,t,0,!(t&1),1);return s;}
S target(array<int,3> q){S s{};for(int t=0;t<T;t++){int l0=-1,h0=-1;array<int,3> u{},v{};for(int l=0;l<2;l++){int c=l;for(int i=0;i<3;i++){int z=q[i]+c;u[i]=z%10;c=z/10;}if(c==l){l0=l;break;}}for(int h=0;h<2;h++){int c=h;for(int i=2;i>=0;i--){int z=q[i]+c;v[i]=z%10;c=z/10;}if(c==h){h0=h;break;}}assert(l0>=0&&h0>=0);s=add(s,t,l0,h0,v[2]);for(int i=0;i<3;i++)q[i]=u[i]+v[(i+((t&1)?0:2))%3];}return s;}
struct Block{int l,h,v,lf,hf;bool operator==(Block b)const{return l==b.l&&h==b.h&&v==b.v&&lf==b.lf&&hf==b.hf;}};
Block block(S s,int t){return {L(s,t),H(s,t),V(s,t),L(s,t+1),H(s,t+1)};}
int qG(Block b){int q=-1;for(int x=0;x<=18;x++)if((x+b.h)%10==b.v)for(int l=0;l<2;l++)if((x+l)/10==b.l){assert(q<0||q==x);q=x;}return q;}
struct Edge{int to,mask;};
int main(int argc,char**argv){int d=atoi(argv[1]);bool rootonly=argc>2 && string(argv[2])=="root";bool independent=argc>3 || (argc>2 && string(argv[2])=="check");T=12;array<int,3>w{0,18,9};vector<S> expected{target(w)};for(int j=1;j<=d;j++){rotate(w.begin(),w.end()-1,w.end());expected.push_back(target(w));}int pow=1;for(int j=0;j<d;j++)pow*=19;unordered_map<int,int> ids;vector<vector<Edge>> E;vector<int> key;auto id=[&](int n){auto it=ids.find(n);if(it!=ids.end())return it->second;int i=E.size();ids[n]=i;E.emplace_back();key.push_back(n);return i;};uint64_t arcs=0;
 for(int b=0;b<6;b++){int t=2*b;auto rec=[&](auto&&self,int j,Block right,int from,int to,int mask)->void{if(j==d){if(rootonly&&!(right==Block{0,1,1,0,0}))return;int a=id(b*pow+from),z=id(((b+1)%6)*pow+to);E[a].push_back({z,mask});arcs++;return;}if(independent){
 for(int x=0;x<=18;x++)for(int l=0;l<2;l++){
  if((x+l)/10!=right.l || (x+right.h)%10!=right.v)continue;
  int u=(x+l)%10;
  for(int f=0;f<=18;f++){int v=f-u;if(v<0||v>9)continue;
   for(int lf=0;lf<2;lf++){if((f+lf)/10!=right.lf)continue;
    int end=(f+lf)%10+(f+right.hf)%10;
    if(j==0&&end!=qG(block(expected[0],(t+2)%12)))continue;
    Block left{l,(x+right.h)/10,v,lf,(f+right.hf)/10};
    self(self,j+1,left,from*19+x,to*19+end,mask|((!(left==block(expected[j+1],t)))<<j));
   }
  }
 }
}else{int x=qG(right);if(x<0)return;for(int l=0;l<2;l++){int z=x+l;if(z/10!=right.l)continue;for(int f=z%10;f<=z%10+9;f++)for(int lf=0;lf<2;lf++){int a=f+lf,c=f+right.hf;if(a/10!=right.lf)continue;int end=a%10+c%10;if(j==0&&end!=qG(block(expected[0],(t+2)%12)))continue;Block left{l,(x+right.h)/10,f-z%10,lf,c/10};int m=mask|((!(left==block(expected[j+1],t)))<<j);self(self,j+1,left,from*19+x,to*19+end,m);}}}};rec(rec,0,block(expected[0],t),0,0,0);cout<<"phase "<<b<<" vertices "<<E.size()<<" edges "<<arcs<<endl;}
 // Independent necessary-condition core: repeatedly remove vertices with no incoming or outgoing edge.
 if(independent){int n=E.size();vector<int> in(n),out(n);vector<vector<int>> rev(n);for(int i=0;i<n;i++)for(auto e:E[i]){out[i]++;in[e.to]++;rev[e.to].push_back(i);}deque<int> Q;vector<char> live(n,1);for(int i=0;i<n;i++)if(!in[i]||!out[i])Q.push_back(i);while(!Q.empty()){int i=Q.front();Q.pop_front();if(!live[i])continue;live[i]=0;for(auto e:E[i])if(live[e.to]&&!--in[e.to])Q.push_back(e.to);for(int a:rev[i])if(live[a]&&!--out[a])Q.push_back(a);}int nv=0,mask=0;uint64_t ne=0;for(int i=0;i<n;i++)if(live[i]){nv++;for(auto e:E[i])if(live[e.to]){ne++;mask|=e.mask;}}cout<<"independent core d="<<d<<" vertices="<<nv<<" edges="<<ne<<" mask="<<mask<<endl;return 0;}
 // Tarjan SCC; every edge in an SCC lies on a closed walk (including self loops).
 int N=E.size(),clock=0,cc=0;vector<int> ix(N,-1),lo(N),comp(N,-1),stk;vector<char> on(N);auto dfs=[&](auto&&self,int v)->void{ix[v]=lo[v]=clock++;stk.push_back(v);on[v]=1;for(auto e:E[v]){int z=e.to;if(ix[z]<0){self(self,z);lo[v]=min(lo[v],lo[z]);}else if(on[z])lo[v]=min(lo[v],ix[z]);}if(lo[v]==ix[v]){while(1){int z=stk.back();stk.pop_back();on[z]=0;comp[z]=cc;if(z==v)break;}cc++;}};for(int i=0;i<N;i++)if(ix[i]<0)dfs(dfs,i);vector<int> masks(cc),sz(cc),internal(cc);for(int i=0;i<N;i++){sz[comp[i]]++;for(auto e:E[i])if(comp[i]==comp[e.to]){masks[comp[i]]|=e.mask;internal[comp[i]]++;}}int cyc=0,full=0,best=0;map<int,int> hist;for(int c=0;c<cc;c++)if(internal[c]){cyc++;full+=masks[c]==(1<<d)-1;best=max(best,__builtin_popcount((unsigned)masks[c]));hist[masks[c]]++;}cout<<"d="<<d<<" rootonly="<<rootonly<<" vertices="<<N<<" arcs="<<arcs<<" SCCs="<<cc<<" cyclic="<<cyc<<" full="<<full<<" best="<<best<<" masks=";for(auto [m,n]:hist)cout<<m<<":"<<n<<",";cout<<endl;
}

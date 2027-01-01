#include <bits/stdc++.h>
using namespace std;
using W=string;
struct P{W q,l,r,a,b;};
vector<P> O;
W dec(const string&s){W x;for(char c:s)x+=char(c-48);return x;}
P ports(const W&q){int p=q.size(); P x{q,W(p,0),W(p,0),W(p,0),W(p,0)};int c=0;for(int round=0;round<2;round++)for(int j=0;j<p;j++){x.a[j]=c;int k=q[j]+c;x.l[j]=k%10;c=k/10;}assert(c==x.a[0]);c=0;for(int round=0;round<2;round++)for(int j=p-1;j>=0;j--){int k=q[j]+c;x.r[j]=k%10;c=k/10;x.b[j]=c;}assert(c==x.b[0]);return x;}
const char* OR[] = {"5B481?405",":>=<97:45","1:859@09;","40A;9<292","81?4055B4","<97:45:>=","59@09;1:8",";9<29240A","4055B481?",":45:>=<97","09;1:859@","29240A;9<"};
int mod(int j,int p){j%=p;return j<0?j+p:j;}
W step(const W&q,int par,int g){int p=q.size(),e=(par+g)/2,par1=(par+g)%2;auto x=ports(q);W z(p,0);for(int j=0;j<p;j++){assert(q[j]==q[mod(par-1-j,p)]);z[j]=x.l[mod(j+e,p)]+x.l[mod(par1+e-1-j,p)];}assert(!par1||!(z[0]%2));return z;}
W macro(W q,vector<pair<W,int>>* rows=nullptr){int par=0;for(int t=0;t<8;t++){int g=t%4==0;if(rows)rows->push_back({q,par});q=step(q,par,g);par=(par+g)%2;}return q;}
struct E{int v;int d;int w;};
struct Hit{vector<pair<int,int>> path;int shift=0,T=0,p=0,weight=0;};
// Allow signed cut jumps on ANY clock, through exact equal-output overlaps.
// The shift radius K is a search parameter, not a completeness claim.
int K=4;
optional<Hit> seam(const vector<pair<W,int>>&rows,int shift,bool strict){int L=rows.size(),p=rows[0].first.size(),T=lcm(12,L),n=9*p,N=T*n;
 vector<vector<E>> es(N);vector<vector<int>> rev(N);vector<int> deg(N,0);
 for(int t=0;t<T;t++){
  auto &q=rows[(t+shift)%L].first;auto&q1=rows[(t+shift+1)%L].first;int par=rows[(t+shift)%L].second,g=t%4==0,e=(par+g)/2;const auto &o=O[t%12];const auto&o1=O[(t+1)%12];auto x=ports(q);int count=0;
  for(int i=0;i<9;i++)for(int j=0;j<p;j++){
   if(o.a[i]!=x.a[j]||o.b[i]!=x.a[mod(par-j,p)])continue;int u=t*n+i*p+j;
   auto equal=[&](int a){return o1.q[mod(i+a,9)]==q1[mod(j+a-e,p)];};
   int lo=0,hi=g;while(lo>-K&&equal(lo-1))lo--;while(hi<g+K&&equal(hi))hi++;
   for(int d=lo;d<=hi;d++){
    if(g&&((d<=0&&o.r[mod(i-1,9)]!=x.l[mod(par-j,p)])||(d>=1&&o.l[i]!=x.l[j])))continue;
    int v=((t+1)%T)*n+mod(i+d,9)*p+mod(j+d-e,p);es[u].push_back({v,d,2*d-g});rev[v].push_back(u);deg[u]++;count++;
   }
  }
  if(!count)return nullopt;
 }
 deque<int> kill;for(int u=0;u<N;u++)if(!deg[u])kill.push_back(u);while(!kill.empty()){int v=kill.front();kill.pop_front();for(int u:rev[v])if(deg[u]>0&&--deg[u]==0)kill.push_back(u);}
 vector<int> live;for(int u=0;u<N;u++)if(deg[u])live.push_back(u);if(live.empty())return nullopt;
 // Kosaraju over the surviving graph, then solve two independent one-weight
 // cycle inequalities within EACH SCC. All closed walks have positive total E.
 vector<uint8_t> seen(N,0);vector<int> order;for(int u:live)if(!seen[u]){vector<pair<int,int>> stack{{u,0}};seen[u]=1;while(!stack.empty()){auto&[v,k]=stack.back();if(k==(int)es[v].size()){order.push_back(v);stack.pop_back();continue;}int w=es[v][k++].v;if(deg[w]&&!seen[w]){seen[w]=1;stack.push_back({w,0});}}}
 vector<int> cid(N,-1);vector<vector<int>> comps;reverse(order.begin(),order.end());for(int u:order)if(cid[u]<0){int id=comps.size();comps.push_back({u});cid[u]=id;for(size_t i=0;i<comps[id].size();i++)for(int v:rev[comps[id][i]])if(deg[v]&&cid[v]<0){cid[v]=id;comps[id].push_back(v);}}
 vector<int> dist(N),pred(N),pd(N),color(N),parent(N),dd(N);
 using Path=vector<pair<int,int>>;
 auto cycle=[&](int id,int mode)->Path{auto&vs=comps[id];for(int u:vs){dist[u]=0;pred[u]=-1;color[u]=0;parent[u]=-1;}auto weight=[&](E a){return mode==0?a.w:-a.d;};int v=-1;
  for(size_t k=0;k<vs.size();k++){v=-1;for(int u:vs)for(auto a:es[u])if(cid[a.v]==id&&dist[a.v]>dist[u]+weight(a)){dist[a.v]=dist[u]+weight(a);pred[a.v]=u;pd[a.v]=a.d;v=a.v;}if(v<0)break;}
  Path out;if(v>=0){for(size_t k=0;k<vs.size();k++){v=pred[v];assert(v>=0);}int start=v;do{out.push_back({pred[v],pd[v]});v=pred[v];}while(v!=start);reverse(out.begin(),out.end());return out;}
  for(int u:vs)if(!color[u]){vector<pair<int,int>> st{{u,0}};color[u]=1;while(!st.empty()){auto&[a,k]=st.back();if(k==(int)es[a].size()){color[a]=2;st.pop_back();continue;}auto z=es[a][k++];int b=z.v;if(cid[b]!=id||dist[b]!=dist[a]+weight(z))continue;if(color[b]==1){out={{a,z.d}};for(int v=a;v!=b;v=parent[v])out.push_back({parent[v],dd[v]});reverse(out.begin(),out.end());return out;}if(!color[b]){color[b]=1;parent[b]=a;dd[b]=z.d;st.push_back({b,0});}}}
  return out;
 };
 auto counts=[&](const Path&a){long long D=0,G=0;for(auto[u,d]:a){D+=d;G+=((u/n)%4==0);}return pair<long long,long long>(D,G);};
 auto connect=[&](int id,int a,int b){for(int u:comps[id])parent[u]=-1;vector<int>todo{a};parent[a]=a;for(size_t k=0;k<todo.size()&&parent[b]<0;k++)for(auto z:es[todo[k]])if(cid[z.v]==id&&parent[z.v]<0){parent[z.v]=todo[k];dd[z.v]=z.d;todo.push_back(z.v);}assert(parent[b]>=0);Path w;for(int v=b;v!=a;v=parent[v])w.push_back({parent[v],dd[v]});reverse(w.begin(),w.end());return w;};
 for(size_t id=0;id<comps.size();id++){
  if(comps[id].size()<(size_t)T)continue;Path a=cycle(id,0);if(a.empty())continue;auto[Da,Ga]=counts(a);assert(2*Da<=Ga);Hit hit;hit.shift=shift;hit.T=T;hit.p=p;
  if(Da>=0)hit.path=a;else{Path b=cycle(id,1);if(b.empty())continue;auto[Db,Gb]=counts(b);assert(Db>=0);if(2*Db<=Gb)hit.path=b;else{
   Path ab=connect(id,a[0].first,b[0].first),ba=connect(id,b[0].first,a[0].first);auto[Dc,Gc]=counts(ab);auto[Dr,Gr]=counts(ba);Dc+=Dr;Gc+=Gr;
   long long c=max(1LL,(-Dc)/Db+2);long long reps=1;while(2*(Dc+c*Db)>Gc+reps*(Db*Ga-Da*Gb)+c*Gb)reps++;
   if(reps*Db*(long long)a.size()+(-reps*Da+c)*(long long)b.size()>10000000){cerr<<"constructive walk >10M edges; unexpanded valid combination\n";continue;}
   for(long long j=0;j<reps*Db;j++)hit.path.insert(hit.path.end(),a.begin(),a.end());hit.path.insert(hit.path.end(),ab.begin(),ab.end());for(long long j=0;j<-reps*Da+c;j++)hit.path.insert(hit.path.end(),b.begin(),b.end());hit.path.insert(hit.path.end(),ba.begin(),ba.end());
  }}auto[D,G]=counts(hit.path);assert(D>=0&&2*D<=G);hit.weight=2*D-G;return hit;
 }
 return nullopt;
}
void printHit(const vector<pair<W,int>>&r,const Hit&h){int p=h.p,n=9*p;cout<<"HIT p="<<p<<" innerLen="<<r.size()<<" shift="<<h.shift<<" weight="<<h.weight<<" T="<<h.T<<" cycle="<<h.path.size()<<"\n";for(size_t t=0;t<r.size();t++){cout<<"row "<<t<<" "<<r[t].second<<" ";for(unsigned char c:r[t].first)cout<<char(c+48);cout<<"\n";}for(auto[u,d]:h.path)cout<<u/n<<" "<<(u%n)/p<<" "<<u%p<<" "<<d<<"\n";cout<<flush;}
int main(int argc,char**argv){for(auto s:OR)O.push_back(ports(dec(s)));for(int t=0;t<12;t++)for(int i=0;i<9;i++)assert(O[(t+1)%12].q[i]==O[t].l[i]+O[t].r[mod(i-(t%4==0),9)]);int pmin=argc>1?atoi(argv[1]):1,pmax=argc>2?atoi(argv[2]):10;uint64_t limit=argc>3?stoull(argv[3]):1000000;mt19937_64 rng(196);if(argc>4)K=atoi(argv[4]);
 for(int p=pmin;p<=pmax;p++){int m=(p+1)/2;uint64_t total=1;for(int i=0;i<m;i++){if(total>limit/19){total=limit+1;break;}total*=19;}bool exhaustive=total<=limit;uint64_t N=exhaustive?total:limit;unordered_set<W> memo;uint64_t cyc=0,cap=0;map<size_t,uint64_t> hist;
  for(uint64_t idx=0;idx<N;idx++){W q(p,0);uint64_t k=idx;for(int i=0;i<m;i++){q[i]=q[p-1-i]=exhaustive?k%19:rng()%19;k/=19;}unordered_map<W,int> seen;vector<W> path;W v=q;while(!memo.count(v)&&!seen.count(v)&&path.size()<100000){seen.emplace(v,path.size());path.push_back(v);v=macro(v);}if(path.size()>=100000){cap++;continue;}if(seen.count(v)){cyc++;int st=seen[v];hist[path.size()-st]++;vector<pair<W,int>> rows;for(size_t k=st;k<path.size();k++)macro(path[k],&rows);int gcdT=gcd((int)rows.size(),12);for(int shift=0;shift<gcdT;shift+=4){auto h=seam(rows,shift,false);if(h){printHit(rows,*h);return 0;}}}for(auto&s:path)memo.insert(s);
  }cout<<"p="<<p<<" "<<(exhaustive?"exhaustive":"random")<<" inputs="<<N<<" visited="<<memo.size()<<" cycles="<<cyc<<" cap="<<cap<<" lengths";for(auto[k,v]:hist)cout<<" "<<k<<":"<<v;cout<<"\n"<<flush;
 }
}

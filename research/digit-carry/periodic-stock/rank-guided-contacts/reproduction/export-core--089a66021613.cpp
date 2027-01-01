#include <fstream>
#define main quotient_main
#include "../variable-stock-tagged-contact-20270101/scout.cpp"
#undef main
#include <numeric>
struct Stock{int l,r,p;};
struct Rep{Row raw,base;vector<Stock>s;vector<long long>x;W key;};
// Maximal full tiles at each left-to-right cut; prefer largest removable length.
// Interval-DP representation: optimize globally rather than choose the first maximal run.
int policy=0;
Rep encodeP(Row r,int P,int K){
 Rep a;a.raw=r;a.base.c=r.c;int N=r.q.size();
 vector<long long>val(N+1);vector<int>ps(N),rs(N);
 for(int i=N-1;i>=0;--i){val[i]=val[i+1];rs[i]=i+1;
  for(int p=1;p<=P&&i+K*p<=N;p++){
   if(r.q[i]!=r.q[i+p])continue; int j=i+p;while(j<N&&r.q[j]==r.q[j-p])++j;
   int n=(j-i)/p;if(n<K)continue;
   for(int k=K;k<=n;k++){
    int end=i+k*p; long long gain=(k-K)*p;
    long long score=0;
    switch(policy){
     case 0: score=1000*gain+1;break;
     case 1: score=1000*gain+10*p;break;
     case 2: score=1000*gain+100*(k>=K+1)+p;break;
     case 3: score=1000*gain+100*(p==1)+1;break;
     case 4: score=1000*gain+50*p+1;break;
     default: score=1000*gain+10*(k>=K+1)+1;
    }
    if(val[end]+score>val[i]){val[i]=val[end]+score;ps[i]=p;rs[i]=end;}
   }
  }
 }
 for(int i=0;i<N;){int p=ps[i],end=rs[i];if(!p){a.base.q+=r.q[i++];continue;}
  int l=a.base.q.size();a.base.q+=r.q.substr(i,K*p);a.s.push_back({i,end,p});a.x.push_back((end-i)/p-K);a.key+=to_string(l)+":"+to_string(p)+",";i=end;
 }
 a.key=key(a.base)+"|"+a.key;return a;
}
Row expandP(const Rep&a,const vector<long long>&v){assert(v.size()==a.s.size());Row r;r.c=a.raw.c;int i=0;for(int z=0;z<(int)a.s.size();z++){auto s=a.s[z];r.q+=a.raw.q.substr(i,s.l-i);long long n=(s.r-s.l)/s.p+v[z];assert(n>=3&&n*s.p<1000000);auto w=a.raw.q.substr(s.l,s.p);while(n--)r.q+=w;i=s.r;}r.q+=a.raw.q.substr(i);return r;}
struct Move{vector<int>f,w,floor;};
long long salvaged=0, live=0, deadfixed=0, ambiguous=0, partial=0;
Move transport(const Rep&a,const Rep&b,const vector<int>&C,const W&D){
 int L=C.size()-1,g=D.size()-L;Move m;W raw=a.raw.q;if(a.raw.c>=0)raw+=char(a.raw.c);raw.append(a.raw.q.rbegin(),a.raw.q.rend());
 for(int idx=0;idx<(int)a.s.size();idx++){
  auto s=a.s[idx];int p=s.p; vector<array<int,3>>valid;
  auto test=[&](int i){int h=L+g-i;if(i<1||i+p>s.r||h+p>L||i+p>(int)b.raw.q.size())return;
   W lo=raw.substr(i,p),hi=raw.substr(h,p),expected(lo.rbegin(),lo.rend());
   if(g?expected+raw[L-i]!=raw[L-i]+hi:expected!=hi)return;
   if(C[i]!=C[i+p]||C[h]!=C[h+p])return;
   W out;for(int z=0;z<p;z++)out+=char(D[i+z]+D[h+p-1-z]);if(out!=b.raw.q.substr(i,p))return;
   auto it=lower_bound(b.s.begin(),b.s.end(),i,[](const Stock&t,int v){return t.r<=v;});
   if(it==b.s.end()||it->l>i||i+p>it->r||p%it->p)return;
   int k=min({(int)a.x[idx],(s.r-i)/p,(it->r-i)/p,h/p});
   while(k>0&&(C[i]!=C[i+k*p]||C[h]!=C[h-k*p]))--k;
   valid.push_back({int(it-b.s.begin()),k,i});
  };
  test(s.l+2*p);int fixed=valid.empty()?-1:valid[0][0];
  if(!valid.empty()&&valid[0][1]!=(int)a.x[idx])fixed=-1;
  for(int i=s.l+1;i+p<=s.r;i++)if(i!=s.l+2*p)test(i);
  deadfixed+=fixed<0;
  if(valid.empty()){m.f.push_back(-1);m.w.push_back(0);m.floor.push_back(a.x[idx]);continue;}
  int target=valid[0][0],k=valid[0][1];for(auto v:valid){if(v[0]!=target)ambiguous++;if(v[1]>k||(v[1]==k&&b.s[v[0]].r-b.s[v[0]].l>b.s[target].r-b.s[target].l)){target=v[0];k=v[1];}}
  salvaged+=fixed<0;live++;partial+=k<(int)a.x[idx];m.f.push_back(target);m.w.push_back(p/b.s[target].p);m.floor.push_back(a.x[idx]-k);
 }
 return m;
}
vector<long long> push(const Move&m,const vector<long long>&x,int n){vector<long long>y(n);for(int i=0;i<(int)x.size();i++){assert(x[i]>=0);if(x[i]){assert(m.f[i]>=0);y[m.f[i]]+=m.w[i]*x[i];}}return y;}
struct H2{Rep a;Move m;Rep b;};
bool certificate(const vector<H2>&hist,int a,const Rep&end,vector<long long>&d,vector<int>&f){int n=end.x.size();assert(hist[a].a.x.size()==end.x.size());d.resize(n);f.resize(n);for(int i=0;i<n;i++){d[i]=end.x[i]-hist[a].a.x[i];if(d[i]<0)return false;f[i]=i;}for(int t=a;t<(int)hist.size();t++)for(int&i:f)if(i>=0)i=hist[t].m.f[i];for(int i=0;i<n;i++)if(d[i]>0){int j=i;for(int k=0;k<=n;k++){if(j<0)return false;j=f[j];}}return true;}
struct Flow {
 struct Arc{int to,rev; long long cap;};vector<vector<Arc>>g;vector<int>lev,it;
 int node(){g.emplace_back();return g.size()-1;}
 int add(int u,int v,long long cap){int i=g[u].size();g[u].push_back({v,(int)g[v].size(),cap});g[v].push_back({u,i,0});return i;}
 bool bfs(int s,int t){lev.assign(g.size(),-1);vector<int>q{s};lev[s]=0;for(size_t i=0;i<q.size();i++)for(auto a:g[q[i]])if(a.cap&&lev[a.to]<0){lev[a.to]=lev[q[i]]+1;q.push_back(a.to);}return lev[t]>=0;}
 long long dfs(int u,int t,long long f){if(u==t)return f;for(int&i=it[u];i<(int)g[u].size();i++){auto&a=g[u][i];if(a.cap&&lev[a.to]==lev[u]+1){auto d=dfs(a.to,t,min(f,a.cap));if(d){a.cap-=d;g[a.to][a.rev].cap+=d;return d;}}}return 0;}
 long long maxflow(int s,int t){long long ans=0;while(bfs(s,t)){it.assign(g.size(),0);while(auto d=dfs(s,t,1LL<<50))ans+=d;}return ans;}
};
int synthP(const vector<H2>&hist,int a,const Rep&end,vector<long long>&seed){
 const long long INF=1LL<<50;int n=end.x.size(),T=hist.size()-a;Flow F;vector<long long>b;
 auto node=[&](){int z=F.node();b.push_back(0);return z;};
 vector<vector<int>>V(T+1);for(int t=0;t<=T;t++){auto &r=t==T?end:hist[a+t].a;for(auto s:r.s)V[t].push_back(node());}
 vector<int>map(n);iota(map.begin(),map.end(),0);
 for(int t=0;t<T;t++){auto &h=hist[a+t];auto &r=h.a;auto &z=h.b;auto &m=h.m;
  for(int j=0;j<(int)z.x.size();j++)b[V[t+1][j]]=z.x[j]*z.s[j].p;
  for(int i=0;i<(int)r.x.size();i++){int j=m.f[i];long long v=r.x[i]*r.s[i].p;
   if(j<0)b[V[t][i]]-=v;else{b[V[t+1][j]]-=v;long long floor=m.floor[i]*r.s[i].p; b[V[t][i]]-=floor; b[V[t+1][j]]+=floor; F.add(V[t][i],V[t+1][j],INF-floor);}}
  for(int&i:map)if(i>=0)i=m.f[i];
 }
 int sink=node();vector<int>fb(n);for(int i=0;i<n;i++){fb[i]=F.add(V[T][i],V[0][i],INF);int j=i;for(int k=0;k<=n&&j>=0;k++)j=map[j];if(j>=0)F.add(V[T][i],sink,INF);}
 long long total=accumulate(b.begin(),b.end(),0LL);b[sink]=-total;int S=F.node(),Z=F.node();long long supply=0;for(int i=0;i<(int)b.size();i++)if(b[i]>0){F.add(S,i,b[i]);supply+=b[i];}else if(b[i]<0)F.add(i,Z,-b[i]);
 if(F.maxflow(S,Z)!=supply)return 0;
 seed.resize(n);for(int i=0;i<n;i++){long long v=INF-F.g[V[T][i]][fb[i]].cap;int p=end.s[i].p;if(v%p)return 1;seed[i]=v/p;}
 auto x=seed;for(int t=0;t<T;t++){auto &h=hist[a+t];auto &r=h.a;auto &z=h.b;auto y=z.x;auto dx=x;for(int i=0;i<(int)x.size();i++){assert(x[i]>=h.m.floor[i]);dx[i]-=r.x[i];int j=h.m.f[i];if(j<0){assert(dx[i]==0);}else y[j]+=h.m.w[i]*dx[i];}
  auto dy=y;for(int j=0;j<(int)y.size();j++){assert(y[j]>=0);dy[j]-=z.x[j];}bool safe;auto got=step(expandP(r,dx),safe),want=expandP(z,dy);assert(safe&&got.q==want.q&&got.c==want.c);x=move(y);
 }
 for(int i=0;i<n;i++){assert(x[i]>=seed[i]);if(x[i]>seed[i]){int j=i;for(int k=0;k<=n;k++){assert(j>=0);j=map[j];}}}return 2;
}
Row init(mt19937_64&rng,int mode,int k,int P,int K){W A=a3(),B=rev(comp(A)),C=comp(A),D=rev(A);auto st=[&](int v){return W(4+rng()%35,char(v));};if(mode==0){W q=A+st(9)+B+st(18);for(int j=0;j<1+k%5;j++)q+=C+st(9)+D+st(0)+A+st(9)+B+st(18);return{q,18};}if(mode==1||mode==2){int a=4+rng()%20,b=4+rng()%20,c=4+rng()%20,d=4+rng()%20;W tile=C+W(a,9)+D+W(b,0)+A+W(c,9)+B+W(d,18);W q=A+W(c,9)+B+W(d,18);for(int j=0;j<2+k%6;j++)q+=tile;if(mode==2){int pos=rng()%q.size();q[pos]=rng()%19;}return{q,18};}W q;for(int j=0;j<2+k%5;j++){int p=1+rng()%P;W tile;for(int i=0;i<p;i++)tile+=char(rng()%19);for(int r=0;r<K+(int)(rng()%8);r++)q+=tile;for(int i=0;i<(int)(rng()%6);i++)q+=char(rng()%19);}if(q[0]==0)q[0]=1;return{q,rng()%2?-1:2*(int)(rng()%10)};}
// Exact cross-trajectory splicing on equal literal skeletons.
struct GE{int src,dst;H2 h;};
struct GN{W k;vector<int> e;};
int main(int argc,char**argv){int P=argc>1?atoi(argv[1]):12,K=3,mode=argc>2?atoi(argv[2]):0,N=argc>3?atoi(argv[3]):100,T=argc>4?atoi(argv[4]):400,walks=argc>5?atoi(argv[5]):1000;policy=argc>6?atoi(argv[6]):0;
 mt19937_64 rng(19601103+P+mode*100);vector<GN>ns;vector<GE>es;unordered_map<W,int>ids;unordered_map<W,int>eid;
 auto node=[&](const Rep&a){auto it=ids.find(a.key);if(it!=ids.end())return it->second;int z=ns.size();ns.push_back({a.key,{}});ids[a.key]=z;return z;};
 long long transitions=0;int duplicates=0,variants=0,ret=0;vector<int>pool;vector<char>isrepeat;
 auto explore=[&](Rep a,int horizon,bool branch){unordered_map<int,int>local;int found=0;for(int t=0;t<horizon;t++){if(a.raw.q.size()>2500)break;bool safe;vector<int>C;W D;auto next=step(a.raw,safe,&C,&D);if(!safe)break;auto b=encodeP(next,P,K);auto m=transport(a,b,C,D);transitions++;int u=node(a),v=node(b);isrepeat.resize(ns.size());if(local.count(u)&&!isrepeat[u]){isrepeat[u]=1;ret++;found=1;}local[u]=t;W sig=to_string(u)+":"+to_string(v)+"|";auto d=b.x;for(int i=0;i<(int)m.f.size();i++){sig+=to_string(m.f[i])+","+to_string(m.w[i])+","+to_string(m.floor[i])+";";if(m.f[i]>=0)d[m.f[i]]-=m.w[i]*a.x[i];}for(auto x:d)sig+=to_string(x)+",";
 if(!eid.count(sig)){int j=es.size();eid[sig]=j;ns[u].e.push_back(j);es.push_back({u,v,{a,m,b}});if(!a.s.empty()&&(isrepeat[u]||rng()%25==0))pool.push_back(j);}else {duplicates++;if(isrepeat[u]&&rng()%10==0)pool.push_back(eid[sig]);}
 a=move(b);
 }};
 for(int k=0;k<N;k++)explore(encodeP(init(rng,mode,k,P,K),P,K),T,false);
 int B=argc>7?atoi(argv[7]):500;
 for(int k=0;k<B&&!pool.empty();k++){
  int j=pool[rng()%pool.size()];if(k%5!=0){for(int z=0;z<30&&!isrepeat[es[j].src];z++)j=pool[rng()%pool.size()];}auto a=es[j].h.a;auto x=a.x;int n=x.size();if(!n)continue;int i=rng()%n;if(k%3==0){for(int z=0;z<5;z++){int v=rng()%n;if(x[v]<x[i])i=v;}}int typ=rng()%6;if(typ==0)x[i]=0;else if(typ==1)x[i]=1;else if(typ==2)x[i]=2;else if(typ==3)x[i]+=1+rng()%15;else if(typ==4){for(auto&v:x)v=rng()%5;}else {x[i]=rng()%25;if(n>1)x[(i+1)%n]=rng()%25;}if(x==a.x)continue;auto d=x;for(int i=0;i<n;i++)d[i]-=a.x[i];auto rr=expandP(a,d);auto b=encodeP(rr,P,K);if(b.key!=a.key)continue;variants++;explore(move(b),96,true);
 }
 cerr<<"variants="<<variants<<" repeat_nodes="<<ret<<" pool="<<pool.size()<<endl;
 cerr<<"transitions="<<transitions<<" nodes="<<ns.size()<<" edges="<<es.size()<<" dedup="<<duplicates<<endl;
 // Optional targeted variants, using certified single-stock ranks.
 ifstream rf("rank_focus.txt"); int v,i,w,offset; vector<pair<int,int>>targets;
 while(rf>>v>>i>>w>>offset) targets.push_back({v,i});
 int accepted=0, attempts=0; long long before=transitions;
 for(auto [v,i]:targets){assert(v<(int)ns.size()&&!ns[v].e.empty());auto a=es[ns[v].e[0]].h.a;assert(i<(int)a.x.size());
  vector<vector<long long>> choices;
  for(long long z:{0LL,1LL,2LL,3LL,max(0LL,a.x[i]-1),a.x[i]+1,a.x[i]+5,a.x[i]+15}){auto x=a.x;x[i]=z;choices.push_back(x);}
  for(int k:{i-1,i+1})if(k>=0&&k<(int)a.x.size()){for(int z:{0,1,4}){auto x=a.x;x[i]=0;x[k]=z;choices.push_back(x);}}
  sort(choices.begin(),choices.end());choices.erase(unique(choices.begin(),choices.end()),choices.end());
  for(auto x:choices){if(x==a.x)continue;attempts++;auto d=x;for(int j=0;j<(int)x.size();j++)d[j]-=a.x[j];auto r=encodeP(expandP(a,d),P,K);if(r.key!=a.key)continue;accepted++;explore(move(r),96,true);}
 }
 cerr<<"rank targeted attempts="<<attempts<<" accepted="<<accepted<<" added transitions="<<transitions-before<<endl;
 vector<vector<int>>rev(ns.size());vector<int>in(ns.size()),out(ns.size());for(auto&e:es){in[e.dst]++;out[e.src]++;rev[e.dst].push_back(e.src);}vector<int>q;vector<char>dead(ns.size());for(int i=0;i<(int)ns.size();i++)if(!in[i]||!out[i])q.push_back(i),dead[i]=1;
 for(size_t i=0;i<q.size();i++){int u=q[i];for(int e:ns[u].e){int v=es[e].dst;if(!dead[v]&&!--in[v])dead[v]=1,q.push_back(v);}for(int v:rev[u])if(!dead[v]&&!--out[v])dead[v]=1,q.push_back(v);}
 vector<int>core;int branches=0;for(int u=0;u<(int)ns.size();u++)if(!dead[u]){core.push_back(u);auto &e=ns[u].e;e.erase(remove_if(e.begin(),e.end(),[&](int j){return dead[es[j].dst];}),e.end());branches+=e.size()>1;}
 cerr<<"core="<<core.size()<<" branches="<<branches<<endl;if(core.empty())return 0;
 ofstream ctl("controls.txt");long long checks=0;
 auto emit=[&](const Row&r){for(unsigned char q:r.q)ctl<<char('A'+q);ctl<<' '<<r.c;};
 for(int u:core)for(int j:ns[u].e){auto &h=es[j].h;vector<long long>dx(h.a.x.size());
  for(int trial=0;trial<10;trial++){auto y=h.b.x;for(int i=0;i<(int)dx.size();i++){dx[i]=h.m.f[i]<0?0: max((long long)(int(rng()%9)-4),h.m.floor[i]-h.a.x[i]);if(h.m.f[i]>=0)y[h.m.f[i]]+=h.m.w[i]*dx[i];}
   if(any_of(y.begin(),y.end(),[](long long v){return v<0;}))continue;
   for(int k=0;k<(int)y.size();k++)y[k]-=h.b.x[k];auto aa=expandP(h.a,dx),bb=expandP(h.b,y);bool safe;auto got=step(aa,safe);assert(safe&&got.q==bb.q&&got.c==bb.c);emit(aa);ctl<<' ';emit(bb);ctl<<'\n';checks++;
  }
 }
 cerr<<"signed core controls="<<checks<<endl;
 ofstream f(targets.empty()?"core.txt":"core_targeted.txt");
 for(int u:core)for(int j:ns[u].e){auto &e=es[j]; auto &h=e.h; f<<j<<" "<<u<<" "<<e.dst<<" "<<h.a.x.size()<<" "<<h.b.x.size()<<"\n";for(int i=0;i<(int)h.a.x.size();i++)f<<h.a.s[i].p<<" "<<h.a.x[i]<<" "<<h.m.f[i]<<" "<<h.m.w[i]<<" "<<h.m.floor[i]<<"\n";for(int i=0;i<(int)h.b.x.size();i++)f<<h.b.s[i].p<<" "<<h.b.x[i]<<"\n";}
}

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
struct H2{Rep a;Move m;};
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
 for(int t=0;t<T;t++){auto &h=hist[a+t];auto &r=h.a;auto &z=t+1==T?end:hist[a+t+1].a;auto &m=h.m;
  for(int j=0;j<(int)z.x.size();j++)b[V[t+1][j]]=z.x[j]*z.s[j].p;
  for(int i=0;i<(int)r.x.size();i++){int j=m.f[i];long long v=r.x[i]*r.s[i].p;
   if(j<0)b[V[t][i]]-=v;else{b[V[t+1][j]]-=v;long long floor=m.floor[i]*r.s[i].p; b[V[t][i]]-=floor; b[V[t+1][j]]+=floor; F.add(V[t][i],V[t+1][j],INF-floor);}}
  for(int&i:map)if(i>=0)i=m.f[i];
 }
 int sink=node();vector<int>fb(n);for(int i=0;i<n;i++){fb[i]=F.add(V[T][i],V[0][i],INF);int j=i;for(int k=0;k<=n&&j>=0;k++)j=map[j];if(j>=0)F.add(V[T][i],sink,INF);}
 long long total=accumulate(b.begin(),b.end(),0LL);b[sink]=-total;int S=F.node(),Z=F.node();long long supply=0;for(int i=0;i<(int)b.size();i++)if(b[i]>0){F.add(S,i,b[i]);supply+=b[i];}else if(b[i]<0)F.add(i,Z,-b[i]);
 if(F.maxflow(S,Z)!=supply)return 0;
 seed.resize(n);for(int i=0;i<n;i++){long long v=INF-F.g[V[T][i]][fb[i]].cap;int p=end.s[i].p;if(v%p)return 1;seed[i]=v/p;}
 auto x=seed;for(int t=0;t<T;t++){auto &h=hist[a+t];auto &r=h.a;auto &z=t+1==T?end:hist[a+t+1].a;auto y=z.x;auto dx=x;for(int i=0;i<(int)x.size();i++){assert(x[i]>=h.m.floor[i]);dx[i]-=r.x[i];int j=h.m.f[i];if(j<0){assert(dx[i]==0);}else y[j]+=h.m.w[i]*dx[i];}
  auto dy=y;for(int j=0;j<(int)y.size();j++){assert(y[j]>=0);dy[j]-=z.x[j];}bool safe;auto got=step(expandP(r,dx),safe),want=expandP(z,dy);assert(safe&&got.q==want.q&&got.c==want.c);x=move(y);
 }
 for(int i=0;i<n;i++){assert(x[i]>=seed[i]);if(x[i]>seed[i]){int j=i;for(int k=0;k<=n;k++){assert(j>=0);j=map[j];}}}return 2;
}
Row init(mt19937_64&rng,int mode,int k,int P,int K){W A=a3(),B=rev(comp(A)),C=comp(A),D=rev(A);auto st=[&](int v){return W(4+rng()%35,char(v));};if(mode==0){W q=A+st(9)+B+st(18);for(int j=0;j<1+k%5;j++)q+=C+st(9)+D+st(0)+A+st(9)+B+st(18);return{q,18};}if(mode==1||mode==2){int a=4+rng()%20,b=4+rng()%20,c=4+rng()%20,d=4+rng()%20;W tile=C+W(a,9)+D+W(b,0)+A+W(c,9)+B+W(d,18);W q=A+W(c,9)+B+W(d,18);for(int j=0;j<2+k%6;j++)q+=tile;if(mode==2){int pos=rng()%q.size();q[pos]=rng()%19;}return{q,18};}W q;for(int j=0;j<2+k%5;j++){int p=1+rng()%P;W tile;for(int i=0;i<p;i++)tile+=char(rng()%19);for(int r=0;r<K+(int)(rng()%8);r++)q+=tile;for(int i=0;i<(int)(rng()%6);i++)q+=char(rng()%19);}if(q[0]==0)q[0]=1;return{q,rng()%2?-1:2*(int)(rng()%10)};}
int main(int argc,char**argv){int P=argc>1?atoi(argv[1]):6,K=argc>2?atoi(argv[2]):4,mode=argc>3?atoi(argv[3]):0,N=argc>4?atoi(argv[4]):1000,T=argc>5?atoi(argv[5]):800;policy=argc>6?atoi(argv[6]):0;assert(K>=3);mt19937_64 rng(19620301+P*100+K*10+mode);long long edges=0,controls=0,repeat=0,cover=0,dead=0,periodic=0,periodicLive=0,nd=0,unsafe=0,flowTests=0,flowRelaxed=0,flowExact=0,signedControls=0;for(int k=0;k<N;k++){auto a=encodeP(init(rng,mode,k,P,K),P,K);vector<H2>hist;unordered_map<W,vector<int>>seen;for(int t=0;t<T;t++){if(a.raw.q.size()>3500)break;auto &v=seen[a.key];for(int j:v){repeat++;flowTests++;vector<long long>seed;int fs=synthP(hist,j,a,seed);flowRelaxed+=fs>0;flowExact+=fs==2;if(fs==2){cout<<"SYNTHESIZED CANDIDATE "<<j<<" "<<t<<"\n";printrow(hist[j].a.raw);for(auto x:seed)cout<<x<<",";cout<<"\n";return 0;}bool nondec=true;for(int i=0;i<(int)a.x.size();i++)nondec&=a.x[i]>=hist[j].a.x[i];nd+=nondec;vector<long long>d;vector<int>f;if(certificate(hist,j,a,d,f)){cover++;cout<<"CANDIDATE "<<j<<" "<<t<<"\n";printrow(hist[j].a.raw);for(auto x:d)cout<<x<<",";cout<<"\n";return 0;}}v.push_back(t);bool safe;vector<int>C;W D;auto next=step(a.raw,safe,&C,&D);if(!safe){unsafe++;break;}auto b=encodeP(next,P,K);auto m=transport(a,b,C,D);edges++;for(int i=0;i<(int)m.f.size();i++){dead+=m.f[i]<0;periodic+=a.s[i].p>1;periodicLive+=(a.s[i].p>1&&m.f[i]>=0);}if(edges%17==0){vector<long long>x(a.s.size());for(int i=0;i<(int)x.size();i++)if(m.f[i]>=0)x[i]=1+rng()%3;auto y=push(m,x,b.s.size());bool ss;auto z=step(expandP(a,x),ss);auto expected=expandP(b,y);assert(ss&&z.q==expected.q&&z.c==expected.c);controls++;
 vector<long long>sx(a.s.size()),sy(b.s.size());for(int i=0;i<(int)sx.size();i++)if(m.f[i]>=0){sx[i]=int(rng()%5)-2;sx[i]=max(sx[i],m.floor[i]-a.x[i]);sy[m.f[i]]+=m.w[i]*sx[i];}bool valid=true;for(int i=0;i<(int)sy.size();i++)valid&=b.x[i]+sy[i]>=0;if(valid){bool sc;auto sv=step(expandP(a,sx),sc),se=expandP(b,sy);assert(sc&&sv.q==se.q&&sv.c==se.c);signedControls++;}
 }hist.push_back({move(a),move(m)});a=move(b);}if((k+1)%100==0||k+1==N)cout<<"trials="<<k+1<<" edges="<<edges<<" controls="<<controls<<" repeats="<<repeat<<" nondec="<<nd<<" liveCover="<<cover<<" tagDeaths="<<dead<<" nonhomogeneousTags="<<periodic<<" liveNonhomogeneous="<<periodicLive<<" signedControls="<<signedControls<<" flowTests="<<flowTests<<" flowRelaxed="<<flowRelaxed<<" flowExact="<<flowExact<<" salvaged="<<salvaged<<" live="<<live<<" deadfixed="<<deadfixed<<" partial="<<partial<<" ambiguous="<<ambiguous<<" unsafe="<<unsafe<<endl;}}

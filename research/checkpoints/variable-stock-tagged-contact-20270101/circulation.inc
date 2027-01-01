// Integer circulation synthesis for a given concrete contact macro.
struct Flow {
 struct Arc{int to,rev; long long cap;};vector<vector<Arc>>g;vector<int>lev,it;
 int node(){g.emplace_back();return g.size()-1;}
 int add(int u,int v,long long cap){int i=g[u].size();g[u].push_back({v,(int)g[v].size(),cap});g[v].push_back({u,i,0});return i;}
 bool bfs(int s,int t){lev.assign(g.size(),-1);vector<int>q{s};lev[s]=0;for(size_t i=0;i<q.size();i++)for(auto a:g[q[i]])if(a.cap&&lev[a.to]<0){lev[a.to]=lev[q[i]]+1;q.push_back(a.to);}return lev[t]>=0;}
 long long dfs(int u,int t,long long f){if(u==t)return f;for(int&i=it[u];i<(int)g[u].size();i++){auto&a=g[u][i];if(a.cap&&lev[a.to]==lev[u]+1){auto d=dfs(a.to,t,min(f,a.cap));if(d){a.cap-=d;g[a.to][a.rev].cap+=d;return d;}}}return 0;}
 long long maxflow(int s,int t){long long ans=0;while(bfs(s,t)){it.assign(g.size(),0);while(auto d=dfs(s,t,1LL<<50))ans+=d;}return ans;}
};
bool synth(const vector<H>&hist,int a,const Row&end,const vector<long long>&endx,int K,vector<long long>&seed){
 const long long INF=1LL<<50;int n=endx.size(),T=hist.size()-a;Flow F;vector<long long>b;
 auto newnode=[&](long long supply=0){int z=F.node();b.push_back(supply);return z;};
 vector<vector<int>>V(T+1);for(int t=0;t<=T;t++){int m=t==T?n:hist[a+t].x.size();for(int i=0;i<m;i++)V[t].push_back(newnode());}
 vector<int>map(n);for(int i=0;i<n;i++)map[i]=i;
 for(int t=0;t<T;t++){auto &h=hist[a+t];auto e=edge(h.r,K);auto y=applyedge(e,h.x);vector<int>w(y.size());int v=0;
 for(int j=0;j<(int)y.size();j++){if(y[j]>=0){w[j]=V[t+1][v++];b[w[j]]=e.d[j];}else{w[j]=newnode(e.d[j]-y[j]);}}
 assert(v==(int)V[t+1].size());for(int i=0;i<(int)h.x.size();i++)F.add(V[t][i],w[e.f[i]],INF);for(int&i:map)if(i>=0)i=h.f[i];
 }
 int sink=newnode();vector<int>feedback(n);
 for(int i=0;i<n;i++){feedback[i]=F.add(V[T][i],V[0][i],INF);int j=i;for(int k=0;k<=n&&j>=0;k++)j=map[j];if(j>=0)F.add(V[T][i],sink,INF);}
 long long total=0;for(auto x:b)total+=x;b[sink]=-total;int S=F.node(),Z=F.node();long long supply=0;
 for(int i=0;i<(int)b.size();i++)if(b[i]>0){F.add(S,i,b[i]);supply+=b[i];}else if(b[i]<0)F.add(i,Z,-b[i]);
 assert(supply<=INF);
 if(F.maxflow(S,Z)!=supply)return false;
 seed.resize(n);for(int i=0;i<n;i++)seed[i]=INF-F.g[V[T][i]][feedback[i]].cap;
 Row r=hist[a].r;auto x=seed;vector<H>h2;for(int t=0;t<T;t++){assert(key(r)==key(hist[a+t].r));auto e=advance(r,x,K);assert(e.safe&&e.f==hist[a+t].f);h2.push_back({r,x,e.f});r=e.next;x=e.y;}
 assert(key(r)==key(end));vector<int>f;vector<long long>d;assert(livecover(h2,0,x,f,d));return true;
}

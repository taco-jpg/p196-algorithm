#include "center_lib.hpp"
using U=uint64_t;
int p,N;
vector<array<int,2>> out,first;
vector<int> nextEdge;
int rot(int x,int k){auto q=decode(x,p);rotate(q.begin(),q.begin()+k,q.end());return encode(q);}
struct State{int c,b;};
U key(State s){return U(s.c)*N+s.b;}
State unkey(U x){return {int(x/N),int(x%N)};}
int main(int argc,char**argv){p=atoi(argv[1]);N=1;for(int i=0;i<p;i++)N*=19;out.resize(N);first.assign(N,{-1,-1});nextEdge.resize(2*N,-1);
for(int n=0;n<N;n++){auto t=trans(decode(n,p));out[n]={t.f,t.g};for(int g=0;g<2;g++){int z=out[n][g];if(z<0)continue;nextEdge[2*n+g]=first[z][g];first[z][g]=2*n+g;}}
ifstream f(argv[2]);assert(f);string line;vector<map<int,array<int,2>>> groups;while(getline(f,line)){if(line=="G SCC:")groups.emplace_back();else if(!groups.empty()&&!line.empty()&&isdigit(line[0])){stringstream ss(line);int a,c,x,y;string w,t;ss>>a>>w>>t>>c>>t>>x>>t>>y;assert(ss&&a%11==c);groups.back()[a]={x,y};}}
long long totalRoots=0,totalStates=0,totalEdges=0,totalOld=0,totalCycles=0;int maxFinite=0;
for(auto& E:groups){map<int,vector<pair<int,int>>> in;for(auto [a,e]:E)for(int g=0;g<2;g++)if(E.count(e[g])){assert(centerstep(decode(a/11,p),a%11,g,trans(decode(a/11,p)))==e[g]);in[e[g]].push_back({a,g});}
vector<U> states;unordered_map<U,int> ids;vector<array<int,2>> edge;auto get=[&](U u){auto [it,ins]=ids.emplace(u,states.size());if(ins){states.push_back(u);edge.push_back({-1,-1});}return it->second;};
vector<int> roots;for(auto [z,ar]:in)for(auto [a,g]:ar){int bw=rot(z/11,(p-(g&&(a%11<10)))%p);for(int k=first[bw][g];k>=0;k=nextEdge[k]){int b=k/2;if(b==a/11)continue;int id=get(key({a,b}));roots.push_back(id);}}
sort(roots.begin(),roots.end());roots.erase(unique(roots.begin(),roots.end()),roots.end());long long ec=0;for(size_t i=0;i<states.size();i++){State s=unkey(states[i]);for(auto [a,g]:in[s.c]){int bw=rot(s.b,(p-(g&&(a%11<10)))%p);for(int k=first[bw][g];k>=0;k=nextEdge[k]){int b=k/2;assert(b!=a/11);int id=get(key({a,b}));assert(edge[id][g]<0||edge[id][g]==int(i));if(edge[id][g]<0){ec++;edge[id][g]=i;}}}}
vector<int> indeg(states.size()),q;for(auto a:edge)for(int v:a)if(v>=0)indeg[v]++;for(int i=0;i<(int)states.size();i++)if(!indeg[i])q.push_back(i);vector<int> longest(states.size());for(size_t i=0;i<q.size();i++){int u=q[i];for(int v:edge[u])if(v>=0){longest[v]=max(longest[v],longest[u]+1);if(!--indeg[v])q.push_back(v);}}
int old=0,m=0;for(int r:roots)if(indeg[r])old++;else m=max(m,longest[r]);cout<<"center SCC "<<E.size()<<" roots "<<roots.size()<<" ancestors "<<states.size()<<" edges "<<ec<<" arbitrary-depth roots "<<old<<" unpeeled "<<states.size()-q.size()<<" finite max "<<m<<endl;
if(old){for(int r:roots)if(indeg[r]){auto s=unkey(states[r]);for(int g=0;g<2;g++){int z=E[s.c][g];if(E.count(z)&&out[s.b][g]>=0&&rot(out[s.b][g],g&&(s.c%11<10))==z/11)cout<<" OLD "<<s.c<<" "<<s.b<<" "<<g<<" "<<z<<endl;}}}
totalRoots+=roots.size();totalStates+=states.size();totalEdges+=ec;totalOld+=old;totalCycles+=states.size()-q.size();maxFinite=max(maxFinite,m);}
cout<<"TOTAL roots "<<totalRoots<<" ancestors "<<totalStates<<" edges "<<totalEdges<<" arbitrary-depth roots "<<totalOld<<" unpeeled "<<totalCycles<<" finite max "<<maxFinite<<endl;}

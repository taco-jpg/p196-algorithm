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
vector<int> w=p==4?vector<int>{1,17,17,1}:vector<int>{0,2,3,3,2};vector<int>b=p==4?vector<int>{8,1,1,8}:vector<int>{3,2,0,2,3};rotate(b.begin(),b.begin()+2,b.end());State target{11*encode(w)+(p==4?10:0),encode(b)};
cout<<"period "<<p<<" bulk states "<<N<<" target "<<target.c<<" "<<target.b<<endl;
int C=centerstep(w,target.c%11,1,trans(w));assert(C>=0);assert(rot(out[target.b][1],target.c%11<10)==C/11);
for(int g=0;g<2;g++)for(int e=0;e<=g;e++){int t=rot(target.b,(p-e)%p),cnt=0;for(int j=first[t][g];j>=0;j=nextEdge[j])cnt++;cout<<"secondary preimages g "<<g<<" center rotation "<<e<<" count "<<cnt<<endl;}
cout<<"aligned species equal "<<(target.c/11==target.b)<<endl;
if(target.c/11==target.b)return 0;
vector<U> states{key(target)};unordered_map<U,int> ids{{states[0],0}};vector<array<int,2>> edge(1,{-1,-1});vector<int> depth{0};int maxdepth=0;long long ec=0;for(size_t i=0;i<states.size();i++){State s=unkey(states[i]);for(int g=0;g<2;g++)for(int c=0;c<11;c++){
int e=g&&(c<10);if((g&&((c==10)!=(s.c%11<10)))||(!g&&((c==10)!=(s.c%11==10))))continue;
int cw=rot(s.c/11,(p-e)%p),bw=rot(s.b,(p-e)%p);
for(int j=first[cw][g];j>=0;j=nextEdge[j]){int a=j/2;auto q=decode(a,p);if(centerstep(q,c,g,trans(q))!=s.c)continue;
for(int k=first[bw][g];k>=0;k=nextEdge[k]){int d=k/2;assert(a!=d);U u=key({11*a+c,d});auto [it,ins]=ids.emplace(u,states.size());int id=it->second;if(ins){states.push_back(u);edge.push_back({-1,-1});depth.push_back(depth[i]+1);maxdepth=max(maxdepth,depth.back());}assert(edge[id][g]<0||edge[id][g]==int(i));if(edge[id][g]<0){ec++;edge[id][g]=i;}}}}
if(i%100000==0)cerr<<"processed "<<i<<" discovered "<<states.size()<<endl;}
vector<int> indeg(states.size()),q;for(auto a:edge)for(int v:a)if(v>=0)indeg[v]++;for(int i=0;i<(int)states.size();i++)if(!indeg[i])q.push_back(i);vector<int> longest(states.size());for(size_t i=0;i<q.size();i++){int u=q[i];for(int v:edge[u])if(v>=0){longest[v]=max(longest[v],longest[u]+1);if(!--indeg[v])q.push_back(v);}}
cout<<"ancestor states "<<states.size()<<" edges "<<ec<<" shortest depth max "<<maxdepth<<" cyclic core downstream "<<states.size()-q.size()<<" target longest acyclic incoming path "<<longest[0]<<endl;
if(q.size()==states.size()){int v=0;for(;;){State s=unkey(states[v]);cout<<"state ";for(int x:decode(s.c/11,p))cout<<x<<",";cout<<" center "<<s.c%11<<" secondary ";for(int x:decode(s.b,p))cout<<x<<",";cout<<" depth "<<longest[v]<<endl;if(!longest[v])break;bool found=false;for(int u=0;u<(int)states.size()&&!found;u++)for(int g=0;g<2;g++)if(edge[u][g]==v&&longest[u]+1==longest[v]){v=u;found=true;break;}assert(found);}}}

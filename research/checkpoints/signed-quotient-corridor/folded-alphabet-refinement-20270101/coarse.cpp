#include <bits/stdc++.h>
using namespace std;using U=uint64_t;const unsigned EMPTY=31|(31<<5)|(31<<10),OVER=(1u<<26)-1;
// first three letters in encounter order, last index, adjacency flags
#ifndef TWO
#define TWO 0
#endif
unsigned add(unsigned a,int x){if(a==OVER)return OVER;int f=a&31,s=(a>>5)&31,t=(a>>10)&31,l=(a>>15)&3,m=a>>17;if(f==31)return x|(31<<5)|(31<<10);int j;if(x==f)j=0;else if(s==31||s==x){s=x;j=1;}else if(!TWO&&(t==31||t==x)){t=x;j=2;}else return OVER;if(TWO)m|=1<<(3*l+j);else if(l==j)m|=1<<j;return f|(s<<5)|(t<<10)|(j<<15)|(m<<17);}
U pack(unsigned a,unsigned b,int l,int h,int p,int s){return a|((U)b<<26)|((U)l<<52)|((U)h<<53)|((U)p<<54)|((U)s<<58);}
unsigned vertex(unsigned a,int c){return a*11+c+1;}
int main(int argc,char**argv){bool universal=argc>1;unordered_set<U> edges;unordered_set<unsigned> bad;long long totals=0;
for(int g=0;g<2;g++){unordered_set<U> seen;vector<U> todo;auto push=[&](U u){if(seen.insert(u).second)todo.push_back(u);};push(pack(EMPTY,EMPTY,0,g,g?1:0,0));
for(size_t j=0;j<todo.size();j++){U z=todo[j];unsigned a=z&OVER,b=(z>>26)&OVER;int l=(z>>52)&1,h=(z>>53)&1,p=(z>>54)&15,s=(z>>58)&1;
 if(a!=EMPTY)for(int c=-1;c<=9;c++){int outc=-1,safe=s;unsigned B=b;if(c==-1){if(l!=h)continue;if(g)outc=p;}else{int x=2*c+l;if(x/10!=h)continue;safe|=g?(2*c!=0&&2*c!=11):(2*c>=10);if(g)B=add(B,x%10+p);else outc=x%10;}unsigned v=vertex(a,c);if(!safe||B==OVER){bad.insert(v);continue;}edges.insert(((U)v<<30)|vertex(B,outc));}
 for(int x=(a==EMPTY?1:0);x<=18;x++){unsigned A=add(a,x);if(A==OVER)continue;int d=(x+l)%10,L=(x+l)/10;for(int H=0;H<2;H++)if((x+H)/10==h){int dh=(x+H)%10,y=d+(g?p:dh);unsigned B=add(b,y);if(!universal&&B==OVER)continue;push(pack(A,B,L,H,g?dh:0,s|(g?(x!=0&&x!=11):(x>=10))));}}
 }totals+=todo.size();cerr<<"g="<<g<<" states="<<todo.size()<<" edges="<<edges.size()<<" bad="<<bad.size()<<"\n";
}
unordered_map<unsigned,int> id;vector<unsigned> vertices;auto get=[&](unsigned x){auto [i,b]=id.emplace(x,vertices.size());if(b)vertices.push_back(x);return i->second;};for(U e:edges){get(e>>30);get(e&((1u<<30)-1));}int n=vertices.size();vector<vector<int>> adj(n),rev(n);for(U e:edges){int a=id[e>>30],b=id[e&((1u<<30)-1)];adj[a].push_back(b);rev[b].push_back(a);}vector<int> deg(n),rank(n),q;for(int i=0;i<n;i++){deg[i]=adj[i].size();if(!deg[i])q.push_back(i);}int maxrank=0;for(size_t j=0;j<q.size();j++){int v=q[j];maxrank=max(maxrank,rank[v]);for(int u:rev[v]){rank[u]=max(rank[u],rank[v]+1);if(!--deg[u])q.push_back(u);}}cerr<<"vertices="<<n<<" edges="<<edges.size()<<" states="<<totals<<" live="<<n-q.size()<<" max_removed_rank="<<maxrank<<"\n";
vector<char> live(n,1);q.clear();for(int i=0;i<n;i++)if(bad.count(vertices[i])||adj[i].empty()){live[i]=0;q.push_back(i);}for(size_t j=0;j<q.size();j++)for(int u:rev[q[j]])if(live[u]){live[u]=0;q.push_back(u);}cerr<<"universal_live="<<n-q.size()<<"\n";for(int i=0;i<n;i++)if(live[i])cout<<"U "<<vertices[i]<<"\n";
vector<char> seen(n);vector<int> order;for(int i=0;i<n;i++)if(deg[i]&&!seen[i]){vector<pair<int,int>> st{{i,0}};seen[i]=1;while(st.size()){auto &p=st.back();if(p.second==(int)adj[p.first].size()){order.push_back(p.first);st.pop_back();continue;}int v=adj[p.first][p.second++];if(deg[v]&&!seen[v]){seen[v]=1;st.emplace_back(v,0);}}}vector<int> comp(n,-1),sz;reverse(order.begin(),order.end());for(int i:order)if(comp[i]<0){int c=sz.size();vector<int> st{i};comp[i]=c;for(size_t j=0;j<st.size();j++)for(int v:rev[st[j]])if(deg[v]&&comp[v]<0){comp[v]=c;st.push_back(v);}sz.push_back(st.size());}map<int,int> hist;int cyc=0;for(int i=0;i<n;i++)if(comp[i]>=0&&(sz[comp[i]]>1||find(adj[i].begin(),adj[i].end(),i)!=adj[i].end())){cyc++;for(int v:adj[i])if(comp[v]==comp[i])cout<<"E "<<vertices[i]<<' '<<vertices[v]<<'\n';}for(int x:sz)hist[x]++;cerr<<"cyclic_vertices="<<cyc<<" scc_sizes=";for(auto [a,b]:hist)cerr<<a<<":"<<b<<",";cerr<<"\n";
// All vertices deleted by sink pruning are acyclic singletons. Add them back.
for(int i=0;i<n;i++)if(comp[i]<0){comp[i]=sz.size();sz.push_back(1);}
if(argc<3)return 0;
vector<int> weight(sz.size());ifstream f(argv[2]);assert(f);unsigned v;int w;while(f>>v>>w){int c=comp[id.at(v)];weight[c]=max(weight[c],w);}
vector<vector<int>> cr(sz.size());vector<int> cd(sz.size());
for(U e:edges){int a=comp[id[e>>30]],b=comp[id[e&((1u<<30)-1)]];if(a!=b){cr[b].push_back(a);cd[a]++;}}
vector<int> Q;vector<int> rr=weight;for(int c=0;c<(int)sz.size();c++)if(!cd[c])Q.push_back(c);int bound=0;
for(size_t j=0;j<Q.size();j++){int c=Q[j];bound=max(bound,rr[c]);for(int a:cr[c]){rr[a]=max(rr[a],weight[a]+1+rr[c]);if(!--cd[a])Q.push_back(a);}}
assert(Q.size()==sz.size());cerr<<"condensation vertices="<<sz.size()<<" global safe edge bound="<<bound<<"\n";
}

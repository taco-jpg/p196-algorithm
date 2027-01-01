// Exact physical GFFF exterior graph; compile with -DCLOCK=16 or 32.
// Mode exact: spatial search with temporal ring of CLOCK phases.
// Mode block (CLOCK=16): synchronized spatial-layer overapproximation of
// arbitrary temporal multiples, retaining only cyclic open-block endpoints.
#include <bits/stdc++.h>
using namespace std;
#ifndef CLOCK
#define CLOCK 16
#endif
constexpr int T=CLOCK;
using U=__uint128_t; using Mask=uint32_t;
struct Hash{size_t operator()(U x)const{return uint64_t(x)^(uint64_t(x>>64)*0x9e3779b97f4a7c15ULL);}};
struct Opt{vector<pair<int,int>> a[19];Mask support[19]{};};
Opt opt[T][64];int G[T],offset[T],width[T];
int enc(int l,int h,int z){return l+2*h+4*z;}
int get(U x,int t){return (x>>offset[t])&((1<<width[t])-1);}
U init(){int o=0;U root=0;for(int t=0;t<T;t++){
 G[t]=t%4==0;width[t]=G[t]?6:2;offset[t]=o;o+=width[t];root|=U(enc(0,G[t],G[t]))<<offset[t];
 for(int l=0;l<2;l++)for(int h=0;h<2;h++)for(int z=0;z<(G[t]?10:1);z++)for(int q=0;q<19;q++)for(int v=0;v<2;v++){
 int u=(q+l)/10,A=(q+l)%10,B=q+v-10*h;if(B<0||B>9)continue;int k=A+(G[t]?z:B),y=enc(u,v,G[t]?B:0);auto &a=opt[t][enc(l,h,z)];a.a[q].push_back({k,y});a.support[q]|=1u<<k;}}
 return root;}
int score(U x){int n=0;for(int t=0;t<T;t++){int a=get(x,t),l=a&1,h=(a>>1)&1,z=a>>2;n+=l==h||z!=(G[t]?9*l:0);}return n;}
struct Node{U x;uint32_t parent;uint8_t q;};vector<Node> nodes;unordered_map<U,uint32_t,Hash> seen;array<deque<uint32_t>,T+1> todo;
size_t limit;uint64_t arcs=0;bool capped=false;uint32_t par;int r;Opt* op[T];Mask reach[T+1];int stockCount=0;
void add(U x,int q){arcs++;if(seen.count(x))return;if(nodes.size()>=limit){capped=true;return;}uint32_t j=nodes.size();seen[x]=j;nodes.push_back({x,par,(uint8_t)q});int s=score(x);stockCount+=s==0;todo[s].push_back(j);}
void rec(int j,int q,U y,int at0){if(capped)return;if(j==T){add(y,at0);return;}int t=(r+j)%T;for(auto [k,b]:op[j]->a[q])if(reach[j+1]>>k&1)rec(j+1,k,y|(U(b)<<offset[t]),t==0?q:at0);}
void expand(U x,bool first,const Mask* allowed=nullptr){r=0;if(!allowed){int best=1000;for(int t=0;t<T;t++){int n=0;for(int q=0;q<19;q++)n+=bool(opt[t][get(x,t)].support[q]);if(n<best){best=n;r=t;}}}
 for(int j=0;j<T;j++)op[j]=&opt[(r+j)%T][get(x,(r+j)%T)];
 for(int q0=first?1:0;q0<19&&!capped;q0++){reach[T]=allowed?allowed[q0]:1u<<q0;if(!reach[T])continue;
 for(int j=T-1;j>=0;j--){Mask m=0;for(int q=first?1:0;q<19;q++)if(op[j]->support[q]&reach[j+1])m|=1u<<q;reach[j]=m;}if(reach[0]>>q0&1)rec(0,q0,0,255);}}
void reset(){nodes.clear();seen.clear();for(auto &d:todo)d.clear();arcs=0;stockCount=0;par=UINT32_MAX;}
void exact(U root){reset();add(root,255);size_t j=0;for(;!capped&&!stockCount;j++){int s=0;while(s<=T&&todo[s].empty())s++;if(s>T)break;par=todo[s].front();todo[s].pop_front();expand(nodes[par].x,par==0);if(j%100000==0)cerr<<"expanded "<<j+1<<" states "<<nodes.size()<<" stocks "<<stockCount<<endl;}
 cout<<"exact T="<<T<<" states "<<nodes.size()<<" expanded "<<j<<" arcs including root "<<arcs<<" stocks "<<stockCount<<" capped "<<capped<<endl;
 vector<unsigned> dep(nodes.size());unsigned md=0;for(size_t i=1;i<nodes.size();i++){dep[i]=dep[nodes[i].parent]+1;md=max(md,dep[i]);}cout<<"max discovered tree depth "<<md<<endl;
 if(stockCount){for(size_t j=0;j<nodes.size();j++)if(!score(nodes[j].x)){cout<<"stock path (reverse order)";for(auto k=(uint32_t)j;nodes[k].parent!=UINT32_MAX;k=nodes[k].parent)cout<<" "<<int(nodes[k].q);cout<<endl;break;}}}
void block(U root){assert(T==16);vector<U> layer{root};for(int depth=0;!layer.empty()&&!capped&&depth<100;depth++){bool first=depth==0;Mask rel[19]={};
 for(U x:layer){Mask a[19],b[19];for(int q=0;q<19;q++)a[q]=(!first||q)?1u<<q:0;for(int t=T-1;t>=0;t--){auto &o=opt[t][get(x,t)];for(int q=0;q<19;q++){b[q]=0;if(first&&!q)continue;Mask m=o.support[q];while(m){int k=__builtin_ctz(m);m&=m-1;b[q]|=a[k];}}copy(b,b+19,a);}for(int q=0;q<19;q++)rel[q]|=a[q];}
 Mask closure[19];copy(rel,rel+19,closure);for(int k=0;k<19;k++)for(int q=0;q<19;q++)if(closure[q]>>k&1)closure[q]|=closure[k];Mask allowed[19]={};int edges=0,off=0;for(int q=0;q<19;q++)for(int k=0;k<19;k++)if((rel[q]>>k&1)&&(closure[k]>>q&1)){allowed[q]|=1u<<k;edges++;off+=q!=k;}
 cout<<"depth "<<depth<<" states "<<layer.size()<<" cyclic relation edges "<<edges<<" offdiag "<<off<<flush;reset();for(U x:layer){expand(x,first,allowed);if(capped)break;}
 cout<<" next "<<nodes.size()<<" stock "<<stockCount<<" arcs "<<arcs<<" capped "<<capped<<endl;layer.clear();for(auto n:nodes)layer.push_back(n.x);}}
int main(int argc,char**argv){limit=stoull(argv[2]);U root=init();if(string(argv[1])=="block")block(root);else exact(root);}

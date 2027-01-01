#define main search_main
#include "p196_scc.cpp"
#undef main
int main(){init();auto G=build(0);long long c1=0,c2=0;for(int i=0;i<(int)G.sets.size();i++)if(G.cyclic[G.component[i]]){bool a[19]={},b[361]={};for(U s:G.sets[i])for(auto e:arcs(s,0,3,-1,false)){int j=G.next[i][e.y];if(j<0||G.component[i]!=G.component[j])continue;a[e.x]=1;for(auto f:arcs(e.t,0,3,-1,false)){int h=G.next[j][f.y];if(h<0||G.component[i]!=G.component[h])continue;b[19*e.x+f.x]=1;}}for(bool v:a)c1+=v;for(bool v:b)c2+=v;}cout<<"possible one-input prefixes "<<c1<<" / "<<1094*19<<" two "<<c2<<" / "<<1094*361<<" K4 candidate checks "<<1094LL*381+(c1+c2)*361<<"\n";}

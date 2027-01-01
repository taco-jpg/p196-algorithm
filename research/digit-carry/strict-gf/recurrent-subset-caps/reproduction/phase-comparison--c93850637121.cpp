#define main search_main
#include "p196_scc.cpp"
#undef main
int main(){init();auto A=build(0);unordered_map<vector<U>,int,VH> mapA;for(int i=0;i<(int)A.sets.size();i++)if(A.cyclic[A.component[i]])mapA[A.sets[i]]=i;for(int p:{2,4,6}){auto G=build(p);int matches=0,edges=0;for(int i=0;i<(int)G.sets.size();i++)if(G.cyclic[G.component[i]]){auto it=mapA.find(G.sets[i]);if(it==mapA.end())abort();int j=it->second;matches++;for(int q=0;q<19;q++){int x=G.next[i][q],y=A.next[j][q];bool xx=x>=0&&G.component[x]==G.component[i],yy=y>=0&&A.component[y]==A.component[j];if(xx!=yy||(xx&&G.sets[x]!=A.sets[y]))abort();if(xx)edges++;}}assert(matches==mapA.size());cout<<p<<" identical cyclic subsets "<<matches<<" edges "<<edges<<"\n";}}

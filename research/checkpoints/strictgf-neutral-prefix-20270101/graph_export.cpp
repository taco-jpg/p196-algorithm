#define main previous_main
#include "../strictgf-recurrent-subsets-20270101/p196_scc.cpp"
#undef main
int main(){
  init(); Graph G=build(0);
  for(int c=0;c<(int)G.members.size();c++){
    auto &a=G.members[c];if(a.size()<2)continue;
    int edges=0,branch=0;
    for(int i:a){int d=0;for(int j:G.next[i])if(j>=0&&G.component[j]==c)d++;edges+=d;branch+=d>1;}
    cerr<<"SCC "<<c<<" size "<<a.size()<<" edges "<<edges<<" branches "<<branch<<"\n";
    for(int i:a){cout<<c<<" "<<i<<" "<<G.sets[i].size()<<" ";for(int x=0;x<19;x++){int j=G.next[i][x];if(j>=0&&G.component[j]==c)cout<<x<<":"<<j<<",";}cout<<"\n";}
  }
  auto p=G.reps[861];
  cerr<<"representative ";for(int x:p)cerr<<x<<",";cerr<<"\n";
}

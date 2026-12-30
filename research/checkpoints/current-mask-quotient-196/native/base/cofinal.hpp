#include "tail.hpp"
#include "automata.hpp"
// Pick one incoming edge per unbounded state. Each component contains
// a cycle. Lift a repeated traversal of that cycle to the deterministic
// two-carry automaton. Its periodic part yields a cofinal implication.
struct Completion{
 const DFA& d;int n;
 vector<Hyp> shortest,chosen;
 vector<vector<pair<int,int>>> prev;
 vector<int> live;
 Completion(const DFA&m,const Tail&t):d(m),n(d.table.size()),shortest(n),chosen(n),prev(n){
   vector<int> used(n),q;
   for(int x=1;x<19;x++){
      int u=d.table[0][x];
      if(!used[u]){used[u]=1;q.push_back(u);shortest[u]=Hyp::start().move(d,x);}
   }
   for(int a=0;a<(int)q.size();a++){
      int k=q[a];for(int x=0;x<19;x++){
        int u=d.table[k][x];
        if(!used[u]){used[u]=1;q.push_back(u);shortest[u]=shortest[k].move(d,x);}
      }
   }
   for(int i=0;i<n;i++)if(t.reachable[i]){
      assert(used[i]);live.push_back(i);
      for(int x=0;x<19;x++){
        int j=d.table[i][x];assert(t.reachable[j]);prev[j].emplace_back(i,x);
      }
   }
 }
 vector<int> round(mt19937&rng,int iter){
   vector<int> par(n),lab(n),color(n),trail,order;
   for(int i:live){
      int j=iter==0?0:iter==1?int(prev[i].size()-1):int(rng()%prev[i].size());
      tie(par[i],lab[i])=prev[i][j];
   }
   for(int a:live)if(!color[a]){
      int u=a;trail.clear();
      while(!color[u]){
         trail.push_back(u);color[u]=1;u=par[u];
      }
      if(color[u]==1){
         int p=(int)trail.size()-1;
         while(trail[p]!=u)--p;
         Hyp b=shortest[u];
         unordered_set<Hyp,HashH>s;
         while(s.insert(b).second){
            for(int j=int(trail.size())-1;j>=p;j--)b=b.move(d,lab[trail[j]]);
         }
         chosen[u]=b;color[u]=2;
      }
      while(trail.size()){
         int v=trail.back();trail.pop_back();
         assert(color[par[v]]==2);
         chosen[v]=chosen[par[v]].move(d,lab[v]);color[v]=2;order.push_back(v);
      }
   }
   return order;
 }
 int saturate(Tail& t,int rounds,int seed){
   mt19937 rng(seed);
   DFA b;b.table=d.table;
   int k=0;
   for(;k<rounds&&t.count();k++){
      auto v=round(rng,k);
      b.masks=t.blocked;
      for(int r=0;r<6;r++){
         bool changed=false;
         for(int i:v)if(b.masks[i]!=2047){
            int before=b.masks[i];b.masks[i]|=chosen[i].result(b);changed|=(before!=b.masks[i]);
         }
         if(!changed)break;
      }
      t.blocked=b.masks;
   }
   return k;
 }
};

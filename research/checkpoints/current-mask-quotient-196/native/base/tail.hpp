#pragma once
#include "terminals.hpp"
// In a finite graph with given starting nodes, trim vertices with zero
// indegree after restricting to the reachable subgraph. The vertices left
// have paths from a start of arbitrarily large length. longest counts
// the greatest length of any path to a trimmed vertex.
struct Peel{
 vector<int> deg,live;
 int longest=-1;
 template<class Adj> Peel(int n,vector<int> roots,Adj adj):deg(n,-1),live(roots){
    for(auto i:roots)deg[i]=0;
    for(size_t k=0;k<live.size();k++){
       adj(live[k],[&](int v){if(deg[v]<0){live.push_back(v);deg[v]=0;}++deg[v];});
    }
    vector<int> a;
    for(auto i:live)if(deg[i]==0)a.push_back(i);
    while(!a.empty()){
       vector<int> b;longest++;
       for(int i:a)adj(i,[&](int v){if(!--deg[v])b.push_back(v);});
       a.swap(b);
    }
    live.erase(remove_if(live.begin(),live.end(),[&](int i){return !deg[i];}),live.end());
 }
};
struct Tail{
 int limit=1,n,rounds=0;
 vector<int> blocked;vector<int> reachable;
 size_t considered=0;
 int count() const{int q=0;for(int i=0;i<n;i++)q+=__builtin_popcount((2047^blocked[i])&reachable[i]);return q;}
 explicit Tail(const DFA&d):n(d.table.size()),blocked(n),reachable(n){
    Peel ordinary(n+1,{n},[&](int i,auto emit){
       for(int x=(i==n);x<19;x++)emit(d.table[i==n?0:i][x]);
    });
    limit=max(limit,1+ordinary.longest);
    for(int a:ordinary.live)reachable[a]=2047;
    Peel low(2*n+1,{2*n},[&](int v,auto emit){
       if(v==2*n){
          for(int x=1;x<=9;x++)emit(d.table[0][x]);
          emit(n+d.table[0][11]);
       }else if(v<n)for(int x=0;x<=9;x++)emit(d.table[v][x]);
       else{emit(n+d.table[v-n][0]);emit(n+d.table[v-n][11]);}
    });
    limit=max(limit,1+low.longest);
    for(int v:low.live)blocked[v%n]|=(v<n?63:3);
 }
 void fixedpoint(const DFA&d,const vector<int>&live){
    bool change=true;considered=live.size();
    while(change){
       ++rounds;change=false;
       for(int v:live){
          int a=v/n,i=a%n;
          if(blocked[i]==2047||!reachable[i])continue;
          int j=v%n,s=a/n;
          int before=blocked[i];
          for(auto [z,x,y]:trans[s].ends){
             int dst=x<0?j:d.table[j][x];
             if(blocked[dst]>>y&1)blocked[i]|=1<<z;
          }
          if(before!=blocked[i])change=true;
       }
    }
 }
 void exact(const DFA&d){
    int base=80*n*n;
    // Special start states, followed by the 80 possible inner carry states.
    Peel product(base+2,{base,base+1},[&](int v,auto emit){
       int s=v>=base?(v==base?80:131):v/n/n;
       int i=v>=base?0:v/n%n,j=v>=base?0:v%n;
       for(auto [x,r,y]:trans[s].moves)emit((r*n+d.table[i][x])*n+d.table[j][y]);
    });
    limit=max(limit,1+product.longest);
    fixedpoint(d,product.live);
 }
 bool possible(const DFA&d,const W&w)const{
    int i=d.run(w);
    return (reachable[i]&(2047^blocked[i]))>>(w.back()-65)&1;
 }
};

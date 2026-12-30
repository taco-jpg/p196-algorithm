#pragma once
#include "core.hpp"
bool read_table(istream&f,DFA&d){
 int n;if(!(f>>n))return false;
 d.table.resize(n);d.masks.resize(n);
 for(int i=0;i<n;++i){
   f>>d.masks[i];assert(d.masks[i]>=0&&d.masks[i]<=2047);
   for(int&v:d.table[i]){f>>v;assert(v>=0&&v<n);}
 }if(!f)throw runtime_error("short table");
 return true;
}
struct Proof{
 // From the real orbit at t swap for each word on the path in turn
 // (same state, same center slot), then perform an arithmetic step.
 // The final substituted word hits a palindrome at the given distance.
 int t=-1,dist=-1;
 vector<W> path;
 void dump(ostream& os)const{
    os<<t<<' '<<dist;for(auto&w:path)os<<' '<<w;os<<'\n';
 }
};
struct FEntry{int pred;W w;};
vector<pair<W,int>> quickneg(int pairs,int look){
 vector<pair<W,int>> negs;
 for(int l=0;l<=pairs;l++){
    W p;
    function<void()> rec=[&](){
       if(int(p.size())==l){
          for(int z=p.empty()?2:0;z<11;z++){
             W w=p+char(65+z);int d=eventually(w,look);
             if(d>=0)negs.emplace_back(w,d);
          }
       }else for(char c=p.empty()?'b':'a';c<='s';c++){p.push_back(c);rec();p.pop_back();}
    };
    rec();
 }
 return negs;
}
Proof solve_terminals(DFA&d,const vector<W>&actual,const vector<pair<W,int>>&shortneg,int horizon,int maxprod=2000000){
  fill(d.masks.begin(),d.masks.end(),0);
  auto cell=[&](const W&w){return 11*d.run(w)+(w.back()-65);};
  unordered_map<int,FEntry> forced;
  auto insist=[&](int k,int pred,W w){
     if(!forced.count(k)){forced.emplace(k,FEntry{pred,w});d.masks[k/11]|=1<<(k%11);return true;}
     return false;
  };
  auto reject=[&](int k,W last,int depth){
     vector<W> p{last};
     while(forced.at(k).pred>=0){auto&t=forced.at(k);p.push_back(t.w);k=t.pred;}
     int t=-forced.at(k).pred-1;
     reverse(p.begin(),p.end());
     return Proof{t,depth,p};
  };
  int n=min(int(actual.size()),horizon);
  for(int t=0;t<n;t++)insist(cell(actual[t]),-t-1,"");
  for(auto& [w,dist]:shortneg)if(d.accept(w))return reject(cell(w),w,dist);
  for(;;) {
     auto neg=unsafe(d,1);
     if(!neg.empty())return reject(cell(neg[0]),neg[0],0);
     auto r=check(d,200,36,maxprod);
     // A short terminating decimal history suffices even before saturation.
     for(const auto& c:r.cs)if(c.fails>=0)return reject(cell(c.in),c.in,c.fails);
     if(r.cs.empty())return Proof{r.exhausted?-1:-2,-1,{}};
     for(auto&c:r.cs)insist(cell(c.out),cell(c.in),c.in);
     for(auto& [w,dist]:shortneg)if(d.accept(w))return reject(cell(w),w,dist);
  }
}
void prove(const DFA&d,const Proof&pf,const vector<W>&actual){
  W w=actual.at(pf.t);
  for(int i=0;i<int(pf.path.size());i++){
     const W&v=pf.path[i];
     assert(valid(v)&&d.run(w)==d.run(v)&&w.back()==v.back());
     w=stepword(v);
  }
  assert(!pf.path.empty()&&eventually(pf.path.back(),pf.dist)==pf.dist);
}

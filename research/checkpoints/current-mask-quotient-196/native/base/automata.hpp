#pragma once
#include "core.hpp"
struct line {
 array<int,20> sig;
 bool operator==(const line&b)const{return sig==b.sig;}
};
struct hashline {
 size_t operator()(const line&r)const{
    uint64_t h=0;for(int a:r.sig)h=(h+unsigned(a))*0x9e3779b97f4a7c15ULL;return h;
 }
};
DFA minimize(const DFA&d){
 int n=d.table.size();vector<int> u(n),v(n);int prev=1;
 for(;;){
    unordered_map<line,int,hashline> ids;ids.reserve(n/2+4);
    for(int i=0;i<n;i++){
       line l;l.sig[19]=d.masks[i];
       for(int x=0;x<19;x++)l.sig[x]=u[d.table[i][x]];
       v[i]=ids.emplace(l,ids.size()).first->second;
    }
    u.swap(v);
    if((int)ids.size()==prev)break;
    prev=ids.size();
 }
 DFA r;r.masks.resize(prev);r.table.resize(prev);
 for(int i=0;i<n;i++){
    r.masks[u[i]]=d.masks[i];for(int x=0;x<19;x++)r.table[u[i]][x]=u[d.table[i][x]];
 }return r;
}
DFA safe_base(){
 DFA d;d.table.resize(5);d.masks={2047^63,2047^63,2047^3,2047,0};
 for(int x=0;x<19;x++){
    d.table[0][x]=!x?4:x<=9?1:x==11?2:3;
    d.table[1][x]=x<=9?1:3;
    d.table[2][x]=(x==0||x==11)?2:3;
    d.table[3][x]=3;d.table[4][x]=4;
 }
 return d;
}
struct Hyp{
 int low;
 int q[2],d[2];
 static Hyp start(){return {0,{0,0},{-1,1}};}
 Hyp move(const DFA&out,int x)const {
   Hyp dest;dest.low=(x+low)/10;
   for(int b=0;b<2;b++){
      int h=(x+b)/10,hi=(x+b)%10;
      dest.q[b]=out.table[q[h]][(x+low)%10+(d[h]<0?hi:d[h])];
      dest.d[b]=(d[h]<0?-1:hi);
   }return dest;
 }
 int result(const DFA&out)const {
   int y=(d[low]<0?0:d[low]+1);
   int mask=out.masks[q[low]]>>y&1;
   for(int a=0;a<10;a++){
      int u=2*a+low,h=u/10,v=u%10;
      int i=d[h]<0?q[h]:out.table[q[h]][v+d[h]];
      int z=d[h]<0?v+1:0;
      mask|=((out.masks[i]>>z)&1)<<(a+1);
   }return mask;
 }
 bool operator==(const Hyp&r)const{return low==r.low&&q[0]==r.q[0]&&q[1]==r.q[1]&&d[0]==r.d[0]&&d[1]==r.d[1];}
};
struct HashH{
 size_t operator()(const Hyp&a)const{
   return ((((uint64_t(a.q[0])*100000007+a.q[1])*16+a.d[0]+1)*16+a.d[1]+1)*2+a.low)*0x9e3779b97f4a7c15ULL;
 }
};
DFA preimage(const DFA&d,int maxN){
 vector<Hyp> states;
 unordered_map<Hyp,int,HashH> mp;
 auto put=[&](const Hyp&u){
   auto [it,inserted]=mp.emplace(u,mp.size());if(inserted)states.push_back(u);return it->second;
 };
 put(Hyp::start());DFA res;
 for(size_t i=0;i<states.size();i++){
    if(states.size()>size_t(maxN))throw runtime_error("preimage limit");
    auto h=states[i];Row row;
    for(int x=0;x<19;x++)row[x]=put(h.move(d,x));
    res.table.push_back(row);res.masks.push_back(h.result(d));
 }return res;
}
DFA meet(const DFA&d,const DFA&e,int maxN=2000000){
 vector<pair<int,int>> states;
 unordered_map<uint64_t,int> mp;
 auto put=[&](int a,int b){
   auto [it,inserted]=mp.emplace(uint64_t(a)*e.table.size()+b,mp.size());
   if(inserted)states.emplace_back(a,b);
   return it->second;
 };
 put(0,0);DFA res;
 for(size_t i=0;i<states.size();i++){
    if(states.size()>size_t(maxN))throw runtime_error("intersection limit");
    auto [a,b]=states[i];Row row;
    for(int x=0;x<19;x++)row[x]=put(d.table[a][x],e.table[b][x]);
    res.table.push_back(row);res.masks.push_back(d.masks[a]&e.masks[b]);
 }return res;
}
DFA safe_prefix(int k,int cap=1500000,bool verbose=false){
 DFA s=safe_base(),d=s;
 for(int j=2;j<=k;j++){
   DFA pre=preimage(d,cap);DFA nxt=meet(s,pre,cap);
   bool stable=nxt.table.size()==0;
   DFA m=minimize(nxt);
   if(verbose)cerr<<j<<" raw "<<pre.table.size()<<" intersect "<<nxt.table.size()<<" minimized "<<m.table.size()<<endl;
   stable=(m.masks==d.masks&&m.table==d.table);
   d=move(m);if(stable){cerr<<"FIXPOINT "<<j<<endl;break;}
 }
 return d;
}

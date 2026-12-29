#pragma once
#include <bits/stdc++.h>
using namespace std;
using W=string;
using Row=array<int,19>;
W stepword(const W& w){
 int k=w.size()-1,n=2*k+(w.back()!='A'),c=0;
 vector<int> d(n+1);
 for(int i=0;i<n;i++) {
   int v=(i<k?w[i]-'a':(i==k&&w.back()!='A'?2*(w.back()-'B'):w[n-1-i]-'a'))+c;
   d[i]=v%10;c=v/10;
 }
 if(c)d[n++]=c;
 W z(n/2+1,'A');
 for(int i=0;i<n/2;i++)z[i]='a'+d[i]+d[n-1-i];
 if(n%2)z.back()='B'+d[n/2];
 return z;
}
bool valid(const W&w){return w.size()==1?w[0]>'B':w[0]>'a';}
bool bad(const W&w){
 bool a=w.back()<='F', b=w.front()=='l'&&w.back()<='B';
 for(int j=0;j<(int)w.size()-1;++j){a&=w[j]<='j'; b&=(w[j]=='l'||w[j]=='a');}
 return a||b;
}
int eventually(W w,int depth){
 for(int i=0;i<=depth;i++){
    if(bad(w))return i;
    if(i!=depth)w=stepword(w);
 }return -1;
}
vector<W> orbit(int t){
 vector<W> u{"hK"};
 while(t--)u.push_back(stepword(u.back()));
 return u;
}
struct DFA{
 vector<Row> table;
 vector<int> masks;
 int run(const W& w)const{
  int i=0;for(char c:w)if(c>='a')i=table[i][c-'a'];return i;
 }
 bool accept(const W&w)const{return masks[run(w)]>>(w.back()-'A')&1;}
 void dump(ostream&o)const{
  o<<table.size()<<"\n";for(int i=0;i<(int)table.size();i++){
    o<<masks[i];for(int v:table[i])o<<' '<<v;o<<'\n';
  }
 }
};
struct Trans {
 struct Step{int x,r,y;};
 struct End{int z,x,y;};
 vector<Step> moves;
 vector<End> ends;
};
const auto trans=[](){
 array<Trans,160> tr;
 // Low-state carry, high carry, guessed overflow and delayed high digit.
 auto ix=[](int g,int l,int h,int d,int st){return ((((g*2+l)*2+h)*10+d)*1)+80*(1-st);};
 for(int st=0;st<=1;st++)for(int g=0;g<=1;g++)for(int l=0;l<=1;l++)
 for(int h=0;h<=1;h++)for(int d=0;d<10;d++){
    int i=ix(g,l,h,d,st);
    if(!st && !(!l&&h==g&&d==g))continue;
    auto&t=tr[i];
    for(int x=!st;x<19;x++)for(int u=0;u<=1;u++)if((x+u)/10==h)
       t.moves.push_back({x,ix(g,(x+l)/10,u,g?(x+u)%10:0,1),(x+l)%10+(g?d:(x+u)%10)});
    if(l==h&&st)t.ends.push_back({0,-1,g?d+1:0});
    for(int v=!st;v<10;v++)if((2*v+l)/10==h){
       int q=(2*v+l)%10;t.ends.push_back({v+1,g?d+q:-1,g?0:q+1});
    }
 }return tr;
}();
struct Counter{
 W in,out;
 int fails;
};
struct PNode{int i,j,s,parent;char c;};
struct Result{
 vector<Counter> cs;
 size_t visited=0;bool exhausted=false;
};
// Exhaust the product or return one or more explicit failed implications.
// Only states with a path to acceptance need to be expanded on the input side.
Result check(const DFA&D,int batch,int look,int cap=2000000) {
 int n=D.table.size(); vector<vector<int>> from(n);vector<int> core(n),q;
 for(int i=0;i<n;i++){
    for(int k:D.table[i])from[k].push_back(i);
    if(D.masks[i])q.push_back(i),core[i]=1;
 }
 for(int u=0;u<(int)q.size();u++)for(int v:from[q[u]])if(!core[v])q.push_back(v),core[v]=1;
 vector<PNode> queue;unordered_set<uint64_t> seen;unordered_set<W> unique;
 auto push=[&](int i,int j,int s,int a,char x){
    if(!core[i])return;
    uint64_t key=(uint64_t(i)*n+j)*160+s;
    if(seen.insert(key).second)queue.push_back({i,j,s,a,x});
 };
 push(0,0,80,-1,0);push(0,0,131,-1,0);
 Result ans;
 for(int a=0;a<(int)queue.size();++a){
    auto b=queue[a];auto &t=trans[b.s];
    for(auto [z,x,y]:t.ends){
       if(!(D.masks[b.i]>>z&1))continue;
       int j=(x<0?b.j:D.table[b.j][x]);
       bool closed=(D.masks[j]>>y&1);
       if(closed)continue;
       W w;for(int u=a;queue[u].parent!=-1;u=queue[u].parent)w+=queue[u].c;
       reverse(w.begin(),w.end());w+=char(65+z);
       if(!unique.insert(w).second)continue;
       W v=stepword(w);
       assert(valid(w)&&D.accept(w)&&!D.accept(v)&&D.run(v)==j&&v.back()==y+65);
       ans.cs.push_back({w,v,eventually(w,look)});
       if((int)ans.cs.size()>=batch){ans.visited=queue.size();return ans;}
    }
    for(auto [x,r,y]:t.moves)push(D.table[b.i][x],D.table[b.j][y],r,a,char(97+x));
    if((int)queue.size()>=cap){ans.visited=queue.size();return ans;}
 }
 ans.visited=queue.size();ans.exhausted=true;return ans;
}
// Safety can be checked independently of the carry transducer.
vector<W> unsafe(const DFA&D,int limit){
 vector<W> r; vector<tuple<int,int,W>> q{{0,0,""}};set<pair<int,int>> seen{{0,0}};
 for(size_t u=0;u<q.size();u++){
    auto [i,m,w]=q[u];int mask=(m==0?60:m==1?63:3)&D.masks[i];
    for(int z=0;z<11;z++)if(mask>>z&1){r.push_back(w+char(65+z));if((int)r.size()>=limit)return r;}
    for(int x=!m;x<19;x++){
       int k=!m?(x<=9?1:x==11?2:3):m==1?(x<=9?1:3):((x==0||x==11)?2:3);
       int j=D.table[i][x];
       if(k<3&&seen.insert({j,k}).second)q.emplace_back(j,k,w+char(97+x));
    }
 }return r;
}

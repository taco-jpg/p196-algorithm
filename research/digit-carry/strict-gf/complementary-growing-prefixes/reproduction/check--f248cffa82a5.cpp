// StrictGF GF GF full-port complement obstruction; C++17.
// Exact finite graph, not a finite orbit simulation or a Lean kernel proof.
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using P = array<int,4>;
using P8 = array<int,8>;
constexpr int N=25600;
constexpr int G[4]={1,0,1,0};
constexpr int H[8][3]={{17,5,0},{8,13,5},{17,6,11},{8,14,8},
                       {17,8,17},{8,16,16},{17,13,14},{8,12,9}};
struct Arc{int t,y;};
vector<Arc> A[N][19];
int C[N],T[N];
int enc(P s){return ((s[0]*4+s[1]/10)*40+s[2])*4+s[3]/10;}
P dec(int s){P a; a[3]=10*(s%4);s/=4;a[2]=s%40;s/=40;
 a[1]=10*(s%4);s/=4;a[0]=s;return a;}
vector<Arc> one(int g,int p,int q){
 int l=p/20,h=p/10%2,d=p%10;vector<Arc> out;
 for(int b=0;b<2;b++)if((q+b)/10==h)
  out.push_back({20*((q+l)/10)+10*b+(g?(q+b)%10:0),
                 (q+l)%10+(g?d:(q+b)%10)});
 return out;
}
void rec(const P&s,int i,int q,P t,vector<Arc>&out){
 if(i==4){out.push_back({enc(t),q});return;}
 for(auto a:one(G[i],s[i],q)){t[i]=a.t;rec(s,i+1,a.y,t,out);}
}
// True terminal: even -> odd -> odd -> even (one extra pair) -> even.
int terminal(P s){
 if(s[0]/20!=s[0]/10%2)return -1;
 int c=s[0]%10,v=2*c+s[1]/20;
 if(v/10!=s[1]/10%2)return -1;
 c=v%10;
 v=2*c+s[2]/20;if(v/10!=s[2]/10%2)return -1;
 int x=s[2]%10+v%10,ans=-1;
 for(auto a:one(0,s[3],x))if(a.t/20==a.t/10%2){
  assert(ans<0||ans==a.y);ans=a.y;}
 return ans;
}
int pack(int p,int q){return p*N+q;}
// Compute the real head states, checking all eight clock rows, including
// row eight = row zero. No assumptions about the unseen suffix.
vector<int> heads(int phase){
 set<P8> states{{11,0,11,0,11,0,11,0}};
 for(int col=0;col<3;col++){
  set<P8> next;
  for(auto s:states){P8 t{};
   function<void(int)> f=[&](int i){
    if(i==8){next.insert(t);return;}
    for(auto a:one(G[i%4],s[i],H[(phase+i)%8][col]))
     if(a.y==H[(phase+i+1)%8][col]){t[i]=a.t;f(i+1);}
   };f(0);
  }states=move(next);
 }
 vector<int> out;for(auto s:states){P p{},q{};
  copy_n(s.begin(),4,p.begin());copy_n(s.begin()+4,4,q.begin());
  out.push_back(pack(enc(p),enc(q)));}
 return out;
}
int main(){
 for(int p=0;p<N;p++){
  P s=dec(p),b=s;assert(enc(s)==p);
  for(int i=0;i<4;i++)b[i]=(G[i]?39:30)-s[i];
  C[p]=enc(b);T[p]=terminal(s);
  for(int x=0;x<19;x++)rec(s,0,x,{},A[p][x]);
 }
 long long macro=0,ce=0;int terminals=0;
 vector<vector<int>> rev(N);vector<int> out(N);
 for(int p=0;p<N;p++){
  assert(C[C[p]]==p);
  if(T[p]>=0){terminals++;assert(T[C[p]]==18-T[p]);}
  else assert(T[C[p]]<0);
  for(int x=0;x<19;x++)for(auto a:A[p][x]){
   macro++;
   auto& v=A[C[p]][18-x];
   assert(any_of(v.begin(),v.end(),[&](Arc b){return b.t==C[a.t]&&b.y==18-a.y;}));
   if(a.y==18-x){ce++;out[p]++;rev[a.t].push_back(p);}
  }
 }
 cout<<"all macro arcs "<<macro<<"; terminal states "<<terminals<<"; complement arcs "<<ce<<"\n";
 // Greatest outgoing core: exact states admitting an infinite path of
 // complement-labelled edges, equivalently reaching a directed cycle.
 vector<int> dead,rank(N);for(int p=0;p<N;p++)if(!out[p])dead.push_back(p);
 for(size_t i=0;i<dead.size();i++)for(int p:rev[dead[i]]){
  rank[p]=max(rank[p],rank[dead[i]]+1);
  if(!--out[p])dead.push_back(p);
 }
 cout<<"infinite-complement live states "<<N-dead.size()<<"\n";
 assert(N-dead.size()==1024);
 for(int phase=0;phase<8;phase+=2){
  vector<int> Q=heads(phase);unordered_map<int,pair<int,int>> seen;
  for(int v:Q)seen[v]={-1,-1};
  const auto nhead=Q.size();int aligned=0,good=0,first=-1,maxRank=-1;
  for(size_t i=0;i<Q.size();i++){
   int v=Q[i],p=v/N,q=v%N;
   if(q==C[p]){aligned++;if(first<0)first=v;if(out[p])good++;else maxRank=max(maxRank,rank[p]);}
   // Exact eight-clock returning anchor: row 0 equals row 8 at this column.
   for(int x=0;x<19;x++)for(auto a:A[p][x])for(auto b:A[q][a.y])if(b.y==x){
    int z=pack(a.t,b.t);if(seen.emplace(z,make_pair(v,x)).second)Q.push_back(z);}
  }
  cout<<"phase "<<phase<<" head states "<<nhead<<" reachable "<<Q.size()
      <<" aligned "<<aligned<<" aligned-live "<<good<<" max complement pairs "<<maxRank<<"\n";
  assert(nhead==16&&Q.size()==234300&&good==0);
  // Drop full-port conjugacy: require only complementary RAW labels
  // in the first and second macro, keeping their independent port histories.
  unordered_map<int,int> ids;for(int i=0;i<(int)Q.size();i++)ids[Q[i]]=i;
  vector<vector<int>> rr(Q.size());vector<int> degree(Q.size()),rnk(Q.size());
  long long pairEdges=0;
  for(int i=0;i<(int)Q.size();i++){
   int p=Q[i]/N,q=Q[i]%N;
   for(int x=0;x<19;x++)for(auto a:A[p][x])if(a.y==18-x)
    for(auto b:A[q][a.y])if(b.y==x){
     int j=ids.at(pack(a.t,b.t));degree[i]++;rr[j].push_back(i);pairEdges++;
    }
  }
  vector<int> dq;for(int i=0;i<(int)Q.size();i++)if(!degree[i])dq.push_back(i);
  for(size_t i=0;i<dq.size();i++)for(int j:rr[dq[i]]){
   rnk[j]=max(rnk[j],rnk[dq[i]]+1);if(!--degree[j])dq.push_back(j);
  }
  cout<<"  raw-complement independent-history edges "<<pairEdges
      <<" live "<<Q.size()-dq.size()<<" maximum dead rank "<<*max_element(rnk.begin(),rnk.end())<<"\n";
  if(dq.size()!=Q.size()){
   int i=0;while(!degree[i])i++;int v=Q[i];
   vector<int>w;for(int a=v;seen.at(a).first>=0;a=seen.at(a).first)w.push_back(seen.at(a).second);reverse(w.begin(),w.end());
   cout<<"  live anchor continuation:";for(int x:w)cout<<" "<<x;cout<<"; p/q ports:";
   for(int x:dec(v/N))cout<<" "<<x;cout<<" /";for(int x:dec(v%N))cout<<" "<<x;cout<<"\n";
  }
  // Alternating 4-clock path morphism: (P,Q) rotates to (Q,P)
  // and the actual terminal letter is promoted with a two-macro return.
  // Only zero-cap, arbitrary raw label pairs (no complement condition).
  // Store the two phase orientations in the same phase-zero canonical graph.
  vector<vector<int>> er(2*Q.size());vector<int> od(2*Q.size());int nvalid=0;long long ne=0;
  for(int i=0;i<(int)Q.size();i++)for(int a=0;a<2;a++){
   int p=Q[i]/N,q=Q[i]%N;if(a)swap(p,q);if(T[p]<0)continue;nvalid++;
   int x=T[p];for(auto b:A[q][x])for(auto c:A[p][b.y])if(c.y==x&&T[b.t]>=0){
    int z=a?pack(b.t,c.t):pack(c.t,b.t);auto it=ids.find(z);if(it==ids.end())abort();
    int u=2*it->second+1-a,v=2*i+a;od[v]++;er[u].push_back(v);ne++;
   }
  }
  vector<int> zq;for(int i=0;i<(int)od.size();i++)if(!od[i])zq.push_back(i);
  for(size_t i=0;i<zq.size();i++)for(int p:er[zq[i]])if(!--od[p])zq.push_back(p);
  cout<<"  alternating-zero-cap valid "<<nvalid<<" edges "<<ne<<" surviving "<<od.size()-zq.size()<<"\n";
  // Two-phase growing-prefix invariant with a genuinely changing cap
  // of zero or one pair; promotion may consume zero, one, or two pairs.
  const int M=20, NV=2*(int)Q.size()*M;
  vector<int> outm(NV),inm(NV);vector<pair<int,int>> em;long long nvm=0;
  auto ok=[&](int p,int cap){if(!cap)return T[p]>=0;for(auto e:A[p][cap-1])if(T[e.t]>=0)return true;return false;};
  for(int i=0;i<(int)Q.size();i++)for(int a=0;a<2;a++){
   int p=Q[i]/N,q=Q[i]%N;if(a)swap(p,q);
   for(int cap=0;cap<20;cap++){
    if(!ok(p,cap))continue;nvm++;int v=(2*i+a)*M+cap;
    vector<vector<int>> words;
    if(!cap)words.push_back({T[p]});else for(auto b:A[p][cap-1])if(T[b.t]>=0)words.push_back({b.y,T[b.t]});
    vector<int> targets;
    for(auto w:words){
     function<void(int,int,int)> prom=[&](int j,int pp,int qq){
      int rem=w.size()-j;
      if(rem<=1){int c=rem?1+w[j]:0;if(ok(pp,c)){
       int z=a?pack(pp,qq):pack(qq,pp);auto it=ids.find(z);if(it==ids.end())abort();targets.push_back((2*it->second+1-a)*M+c);
      }}
      if(j==(int)w.size())return;
      for(auto b:A[pp][w[j]])for(auto c:A[qq][b.y])if(c.y==w[j])prom(j+1,b.t,c.t);
     };prom(0,q,p);
    }
    sort(targets.begin(),targets.end());targets.erase(unique(targets.begin(),targets.end()),targets.end());
    for(int u:targets){outm[v]++;inm[u]++;em.push_back({v,u});}
   }
  }
  vector<int> ofs(NV+1);for(int i=0;i<NV;i++)ofs[i+1]=ofs[i]+inm[i];
  vector<int> preds(em.size());for(auto [v,u]:em)preds[ofs[u]+(--inm[u])]=v;
  vector<int> deadm;for(int v=0;v<NV;v++)if(!outm[v])deadm.push_back(v);
  for(size_t i=0;i<deadm.size();i++)for(int j=ofs[deadm[i]];j<ofs[deadm[i]+1];j++)if(!--outm[preds[j]])deadm.push_back(preds[j]);
  cout<<"  alternating-mixed-cap valid "<<nvm<<" edges "<<em.size()<<" surviving "<<NV-deadm.size()<<"\n";
  if(NV!=(int)deadm.size()){
   int v=0;while(!outm[v])v++;int i=(v/M)/2,a=(v/M)%2,cap=v%M;
   cout<<"  LIVE index "<<i<<" orientation "<<a<<" cap "<<cap<<"\n";
   int q0=Q[i];vector<int>w;for(int b=q0;seen.at(b).first>=0;b=seen.at(b).first)w.push_back(seen.at(b).second);reverse(w.begin(),w.end());cout<<"  anchor:";for(int x:w)cout<<" "<<x;cout<<"\n";
   return 0;
  }
  if(first>=0){vector<int>w;for(int v=first;seen.at(v).first>=0;v=seen.at(v).first)w.push_back(seen.at(v).second);
   reverse(w.begin(),w.end());cout<<"  first finite alignment, added pairs:";for(int x:w)cout<<" "<<x;
   cout<<"; port:";for(int x:dec(first/N))cout<<" "<<x;cout<<"\n";}
 }
 // More permissive than a bounded terminal-cap test: the graph never
 // reaches an infinite complement path even when no terminal is imposed.
 // Hence imposing the exact true terminal cannot repair this mechanism.
}

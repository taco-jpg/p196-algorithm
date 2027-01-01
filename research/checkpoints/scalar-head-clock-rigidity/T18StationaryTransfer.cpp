// Exact C++17 arithmetic replay; not a Lean-kernel certificate.
// For all T18 stationary raw caps meeting a homogeneous matched scalar 6/12
// tail, charge and the true-head potentials in README.md force G=6 or G=9.
// G=9 forces GF^9; G=6 has 57 head-feasible cyclic schedules.
// Both tail phases are tested. All searches are across unbounded spatial width.
// g++ -O3 -std=c++17 T18StationaryTransfer.cpp -o replay && ./replay
//
// Replayed results:
// G6 feasible=57 forward=56 states=8617 edges=8561
// 110001000110001000 BI EXHAUSTED f=92490 b=28800 fi=65601 bi=28800 fe=92489 be=28800
// G9 status=0 states=11265 edges=11264 depth=2
// The exceptional G6 schedule has exhausted the reverse-reachable closure
// (28,800 states), with no intersection with the complete first forward layer
// (or any of the subsequently visited forward states). It is not a bounded
// width exclusion. No result here excludes longer temporal periods or genuinely
// nonstationary caps. No seed or existence proof has been obtained.
#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
struct Hash {size_t operator()(U x) const {return hash<uint64_t>{}(uint64_t(x))^(hash<uint64_t>{}(uint64_t(x>>64))*0x9e3779b97f4a7c15ULL);}};
struct Transfer {
 int T; string g; vector<int> ix; U start=0,target[2]{};
 Transfer(string g):T(g.size()),g(g),ix(T,-1){int k=0;for(int t=0;t<T;t++){if(g[t]=='1')ix[t]=k++;start|=pack(t,0,g[t]=='1',1);} assert(2*T+4*k<=128);for(int p=0;p<2;p++)for(int t=0;t<T;t++){int c=(p+t)%2;target[p]|=pack(t,c,c,6-3*c);}}
 U pack(int t,int a,int h,int d) const {return (U(a)|(U(h)<<1))<<(2*t) | (ix[t]<0?0:U(d)<<(2*T+4*ix[t]));}
 int a(U s,int t)const{return int((s>>(2*t))&1);}
 int h(U s,int t)const{return int((s>>(2*t+1))&1);}
 int d(U s,int t)const{return ix[t]<0?0:int((s>>(2*T+4*ix[t]))&15);}
 void rec(U s,bool rev,bool head,int t,int q,int q0,U v,vector<pair<U,U>>& out,U word)const{
  if(t==T){if(q==q0)out.emplace_back(v,word);return;}
  if(head&&q==0)return;
  for(int bit=0;bit<2;bit++){
   int a0=rev?bit:a(s,t), c=rev?h(s,t):bit;
   int b=(q+a0)/10,L=(q+a0)%10,h0=(q+c)/10,H=(q+c)%10;
   if(rev?b!=a(s,t):h0!=h(s,t))continue;
   U w=word|(U(q)<<(5*t));
   if(ix[t]<0){rec(s,rev,head,t+1,L+H,q0,v|(rev?pack(t,a0,h0,0):pack(t,b,c,0)),out,w);}
   else if(!rev){rec(s,rev,head,t+1,L+d(s,t),q0,v|pack(t,b,c,H),out,w);}
   else if(H==d(s,t))for(int delta=0;delta<10;delta++){
      int r=L+delta;
      if(t==T-1&&r!=q0)continue;
      if(t+1<T&&ix[t+1]>=0&&(r+h(s,t+1))%10!=d(s,t+1))continue;
      rec(s,rev,head,t+1,r,q0,v|pack(t,a0,h0,delta),out,w);
   }
  }
 }
 vector<pair<U,U>> edges(U s,bool rev=false,bool head=false)const{vector<pair<U,U>> out;for(int q=head?1:0;q<=18;q++)rec(s,rev,head,0,q,q,0,out,0);sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return out;}
 struct Node{U state;int depth;};
 struct Result{int status;size_t states,edges;int depth;};
 Result forward(size_t limit)const{
  vector<Node> f{{start,0}};unordered_set<U,Hash> seen;size_t count=0;int depth=0;
  for(size_t i=0;i<f.size();i++){
   Node n=f[i];depth=max(depth,n.depth);
   for(auto [s,w]:edges(n.state,false,i==0)){count++;if(s==target[0]||s==target[1])return{1,f.size(),count,depth};if(seen.insert(s).second){f.push_back({s,n.depth+1});if(f.size()>=limit)return{2,f.size(),count,depth};}}
  }return{0,f.size(),count,depth};
 }
 int bidirectional(size_t limit)const{
  vector<Node> f{{start,0}},b{{target[0],0},{target[1],0}};unordered_set<U,Hash> fs,bs{target[0],target[1]};size_t fi=0,bi=0,fe=0,be=0;
  while(fi<f.size()&&bi<b.size()){
   bool fw=f.size()-fi<=b.size()-bi;
   if(fw){int dep=f[fi].depth;while(fi<f.size()&&f[fi].depth==dep){auto n=f[fi];for(auto [s,w]:edges(n.state,false,fi==0)){fe++;if(fs.insert(s).second){f.push_back({s,dep+1});if(bs.count(s))return 1;if(f.size()>=limit)return 2;}}fi++;}}
   else{int dep=b[bi].depth;while(bi<b.size()&&b[bi].depth==dep){auto n=b[bi];for(auto [s,w]:edges(n.state,true)){be++;if(bs.insert(s).second){b.push_back({s,dep+1});if(fs.count(s))return 1;if(b.size()>=limit)return 2;}}bi++;}}
  }
  cout<<"BI EXHAUSTED f="<<f.size()<<" b="<<b.size()<<" fi="<<fi<<" bi="<<bi<<" fe="<<fe<<" be="<<be<<"\n";return 0;
 }
};
bool headPossible(const string& s){for(int q0=1;q0<=18;q0++){bitset<19> S;S.set(q0);for(char ch:s){bitset<19> R;for(int q=1;q<=18;q++)if(S[q])for(int h=0;h<2;h++){int g=(q+h)/10;if(g==ch-'0'){int r=g?q%10+1:2*q+h;R.set(r);}}S=R;}if(S[q0])return true;}return false;}
int main(){const int T=18;int feasible=0,done=0;size_t ns=0,ne=0;string exceptional="110001000110001000";for(int mask=0;mask<(1<<T);mask++)if(__builtin_popcount(unsigned(mask))==6){string g;for(int t=0;t<T;t++)g+=((mask>>t)&1)?'1':'0';bool canonical=true;for(int j=1;j<T;j++)if(g.substr(j)+g.substr(0,j)>g){canonical=false;break;}if(!canonical||!headPossible(g))continue;feasible++;Transfer x(g);if(g==exceptional){cout<<g<<" ";int status=x.bidirectional(2000000);assert(status==0);continue;}auto r=x.forward(300000);cout<<g<<" status="<<r.status<<" states="<<r.states<<" edges="<<r.edges<<" depth="<<r.depth<<"\n";assert(r.status==0);done++;ns+=r.states;ne+=r.edges;}cout<<"G6 feasible="<<feasible<<" forward="<<done<<" states="<<ns<<" edges="<<ne<<"\n";assert(feasible==57&&done==56);Transfer x("101010101010101010");auto r=x.forward(2000000);cout<<"G9 status="<<r.status<<" states="<<r.states<<" edges="<<r.edges<<" depth="<<r.depth<<"\n";assert(r.status==0);}

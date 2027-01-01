// Exact stationary temporal collar + physical-center tile constructor.
// Build: g++ -O3 -std=c++17 center_tile.cpp -o center_tile
// Run: ./center_tile gf4 ; ./center_tile gf8 ; ./center_tile safe9
// A found tile would be a candidate for a full integer induction; no tile found.
// This is not a finite orbit-survival scan.
#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
struct Edge { U dest,row; }; struct Prev { U par,row; };
int T,K,M; U mask,root;
vector<int> H,G,GI; vector<vector<int>> evenPh;
vector<int> firstG,lastG;
vector<U> Q; unordered_map<U,Prev> prevs;
const U SENT=~0ULL;
U pack(U l,U h,U d){return l|(h<<T)|(d<<(2*T));}
int bit(U n,int t){return (n>>t)&1;}
int dg(U st,int t){return (st>>(2*T+4*GI[t]))&15;}
int letter(U row,int t){return (row>>(5*t))&31;}
void gen(int t,int q,int q0,U l,U h,U D,U u,U b,U d,U row,bool head,vector<Edge>&out){
 if(t==T){if(q==q0)out.push_back({pack(u,b,d),row});return;}
 if(head && q!=H[t])return;
 int a=bit(l,t),s=bit(h,t),lo=(q+a)%10;
 U u2=u|(U((q+a)/10)<<t); bool g=G[t];
 for(int bn=0;bn<2;++bn){
  if((q+bn)/10!=s)continue;
  int hi=(q+bn)%10,nq=lo+(g?((D>>(4*GI[t]))&15):hi);
  gen(t+1,nq,q0,l,h,D,u2,b|(U(bn)<<t),g?d|(U(hi)<<(4*GI[t])):d,
      row|(U(q)<<(5*t)),head,out);
 }
}
vector<Edge> edges(U st,bool head=false){
 vector<Edge> out; U l=st&mask,h=(st>>T)&mask,D=st>>(2*T);
 for(int q=0;q<=18;++q)gen(0,q,q,l,h,D,0,0,0,0,head,out);
 return out;
}
bool term(int j,U st,Edge e){
 auto a=[&](int i){return bit(st,i);};
 auto h=[&](int i){return bit(st,T+i);};
 for(int t:evenPh[j])if(a(t)!=h(t))return false;
 int z=2*dg(st,firstG[j]);
 for(int t=firstG[j]+1;t<=lastG[j];++t){
  if((z+a(t))/10!=h(t))return false;
  if(t==lastG[j]){
   if((z+a(t))%10+dg(st,t)!=letter(e.row,(t+1)%T))return false;
  }else z=2*((z+a(t))%10);
 }
 return true;
}
bool test(int j,U st,U target,vector<Edge>&path){
 if(j==M)return st==target;
 for(auto e:edges(st)){
  if(j+1==M&&e.dest!=target)continue;
  if(!term(j,st,e))continue;
  path.push_back(e);if(test(j+1,e.dest,target,path))return true;path.pop_back();
 }
 return false;
}
void row(U r){for(int t=0;t<T;++t)cout<<letter(r,t)<<" ";cout<<"\n";}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 string mode=argv[1];
 if(mode=="safe9"){H={1,3,7,15,6,13,4,9,10};G={0,0,0,1,0,1,0,1,1};}
 else if(mode=="gf4"||mode=="gf8"){
  int p=mode=="gf4"?4:8;
  for(int t=0;t<p;++t){H.push_back(t%2==0?17:8);G.push_back(t%2==0);}
 }else return 1;
 T=H.size();K=accumulate(G.begin(),G.end(),0);M=K/2;mask=(1ULL<<T)-1;
 assert(T<=12 && K%2==0 && G.back()==1 || mode=="gf4" || mode=="gf8");
 GI.resize(T,-1);int k=0;U h=0,d=0;
 for(int t=0;t<T;++t)if(G[t]){GI[t]=k;h|=1ULL<<t;d|=1ULL<<(4*k++);}
 root=pack(0,h,d);
 // Each segment begins at an even width, passes through one odd width,
 // and ends at the next even width. Trailing flat phases of a GF period
 // must be checked at the next cut.
 evenPh.resize(M);firstG.resize(M,-1);lastG.resize(M,-1);
 vector<int> trailing;
 int j=0;bool odd=false;
 for(int t=0;t<T;++t){
  if(!odd){
   if(j==M){assert(!G[t]);trailing.push_back(t);continue;}
   evenPh[j].push_back(t);if(G[t]){firstG[j]=t;odd=true;}
  }else if(G[t]){lastG[j]=t;odd=false;j++;}
 }
 assert(j==M&&!odd);
 // A trailing even phase occurs after the last new pair, at the
 // same spatial state as the start of the tile.
 evenPh[0].insert(evenPh[0].end(),trailing.begin(),trailing.end());
 for(auto e:edges(root,true))if(prevs.emplace(e.dest,Prev{SENT,e.row}).second)Q.push_back(e.dest);
 size_t next=Q.size();int depth=1;
 for(size_t i=0;i<Q.size();++i){
  if(i==next){next=Q.size();++depth;
   if(depth%10==0)cerr<<"depth "<<depth<<" queue "<<Q.size()-i<<" total "<<Q.size()<<"\n";
  }
  U s=Q[i];vector<Edge> tile;
  // GF also has an even flat phase between successive newly born pairs:
  // evenPh[j] checks it at the destination of the preceding tile edge.
  if(test(0,s,s,tile)){
   cout<<"FOUND depth "<<depth<<" visited "<<Q.size()<<"\n";
   vector<U> rows;for(U st=s;st!=SENT;){auto p=prevs.at(st);rows.push_back(p.row);st=p.par;}
   reverse(rows.begin(),rows.end());cout<<"prefix rows\n";
   for(U r:rows)row(r);cout<<"tile rows\n";for(auto e:tile)row(e.row);return 0;
  }
  for(auto e:edges(s))if(prevs.emplace(e.dest,Prev{s,e.row}).second)Q.push_back(e.dest);
  if(Q.size()>4000000){cerr<<"cap (UNKNOWN)\n";return 2;}
 }
 cout<<"NO tile, total "<<Q.size()<<"\n";
}

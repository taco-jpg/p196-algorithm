// Exact finite space transfer graph for time-periodic GFFF exterior caps.
// Each vertex contains all temporal low/high carry bits and growth delays.
// Each edge is one column, with a literal coefficient at every time.
// Compile: g++ -O3 -std=c++17 p196_chiral_column_graph.cpp -o graph
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <string>
#include <fstream>
#include <unordered_set>
#include <functional>
using U=__uint128_t;
struct Hash{size_t operator()(U x)const{uint64_t a=x,b=x>>64;a^=b+0x9e3779b97f4a7c15ULL+(a<<6)+(a>>2);a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;return a;}};
struct Node{U prev;uint8_t q0;int dist;};
int T=12;int rotation=0;size_t limit=2000000;int sec=12;
int port[12][4]={{1,1,0,8},{0,1,1,0},{0,0,0,0},{0,1,1,0},{1,0,0,3},{0,1,0,0},{0,0,1,0},{0,1,0,0},{1,0,1,4},{0,0,1,0},{0,1,0,0},{0,0,1,0}};
int low(U x,int t){return (x>>(2*t))&1;}
int high(U x,int t){return (x>>(2*t+1))&1;}
int delay(U x,int t){return (x>>(2*T+4*(t/4)))&15;}
U pack(int t,int l,int h,int d){return (U(l)<<(2*t))|(U(h)<<(2*t+1))|((t%4==0)?(U(d)<<(2*T+4*(t/4))):0);}
U head(){U p=0;for(int t=0;t<T;t++)p|=pack(t,0,t%4==0,1);return p;}
U target(){U p=0;for(int t=0;t<T;t++){auto r=port[(t+4*rotation)%12];p|=pack(t,r[1],r[2],r[3]);}return p;}
std::unordered_map<U,Node,Hash> seen;
std::vector<U> queue;
std::unordered_map<U,std::vector<std::pair<U,uint8_t>>,Hash> adj;
U src,goal;
bool first,found=false;
int dist;
void dfs(int t,int q,int q0,U dst){
 if(found)return;
 if(t==T){
  if(q!=q0)return;
  adj[src].push_back({dst,uint8_t(q0)});
  if(seen.emplace(dst,Node{src,uint8_t(q0),dist+1}).second){queue.push_back(dst);}
  return;
 }
 if(first&&q==0)return;
 int l=low(src,t),h=high(src,t),ld=(q+l)%10,nl=(q+l)/10;
 for(int b=0;b<2;b++){
  if((q+b)/10!=h)continue;
  int hd=(q+b)%10;
  int nq=ld+(t%4==0?delay(src,t):hd);
  dfs(t+1,nq,q0,dst|pack(t,nl,b,hd));
 }
}
int main(int argc,char**argv){
 if(argc>1)T=atoi(argv[1]);if(argc>2)rotation=atoi(argv[2]);if(argc>3)limit=atoll(argv[3]);if(argc>4)sec=atoi(argv[4]);
 if(T%12||T>36||rotation<0||rotation>2){std::cerr<<"unsupported\n";return 2;}
 auto begin=std::chrono::steady_clock::now();
 U start=head();goal=target();
 // The first column must be nonzero at every phase. Do not mark the head
 // itself visited until a genuine nonempty word returns to it.
 src=start;dist=0;first=true;
 for(int q=1;q<=18&&!found;q++)dfs(0,q,q,0);
 size_t pos=0;int last=-1;
 while(!found&&pos<queue.size()&&queue.size()<limit){
  src=queue[pos++];dist=seen.at(src).dist;first=false;
  if(dist!=last){std::cerr<<"T="<<T<<" rot="<<rotation<<" depth="<<dist<<" processed="<<pos-1<<" discovered="<<queue.size()<<"\n";last=dist;}
  for(int q=0;q<=18&&!found;q++)dfs(0,q,q,0);
  if((pos&255)==0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()>sec)break;
 }
 if(!found&&pos==queue.size()){
  std::ofstream file("/mnt/data/p196_period3_stock_census.tsv");
  size_t edges=0,cycles=0,proper=0;
  for(U v:queue){auto &a=adj[v];std::sort(a.begin(),a.end());a.erase(std::unique(a.begin(),a.end()),a.end());edges+=a.size();}
  for(U v:queue)for(auto [w,q1]:adj[v])for(auto [x,q2]:adj[w])for(auto [u,q3]:adj[x])if(u==v){
    cycles++;proper+=(v!=w||w!=x||q1!=q2||q2!=q3);
    std::vector<int> cap;U cur=v;while(true){auto n=seen.at(cur);cap.push_back(n.q0);if(n.dist==1)break;cur=n.prev;}std::reverse(cap.begin(),cap.end());
    file<<uint64_t(v)<<"\t"<<uint64_t(w)<<"\t"<<uint64_t(x)<<"\t"<<int(q1)<<","<<int(q2)<<","<<int(q3)<<"\t";for(int z:cap)file<<z<<",";file<<"\n";
  }
  std::cerr<<"EDGES "<<edges<<" CYCLES3 "<<cycles<<" PROPER "<<proper<<"\n";
  std::unordered_map<U,int,Hash> deg;for(U v:queue)deg[v]=0;
  for(U v:queue)for(auto [w,q]:adj[v])if(v!=w)deg[w]++;
  std::vector<U> topo;for(auto [v,d]:deg)if(d==0)topo.push_back(v);
  for(size_t j=0;j<topo.size();j++){U v=topo[j];for(auto [w,q]:adj[v])if(v!=w&&--deg[w]==0)topo.push_back(w);}
  std::cerr<<"NONSELF_TOPO "<<topo.size()<<" OF "<<queue.size()<<"\n";
  std::unordered_map<U,std::vector<U>,Hash> radj;for(U v:queue)for(auto [w,q]:adj[v])radj[w].push_back(v);
  std::unordered_set<U,Hash> done;std::vector<U> order;std::function<void(U)> visit=[&](U v){if(!done.insert(v).second)return;for(auto [w,q]:adj[v])visit(w);order.push_back(v);};for(U v:queue)visit(v);
  done.clear();std::vector<U> component;std::function<void(U)> rev=[&](U v){if(!done.insert(v).second)return;component.push_back(v);for(U w:radj[v])rev(w);};
  std::ofstream cf("/mnt/data/p196_stock_scc.tsv");std::ofstream caps("/mnt/data/p196_stock_scc_caps.tsv");for(auto it=order.rbegin();it!=order.rend();++it){if(done.count(*it))continue;component.clear();rev(*it);if(component.size()<=1)continue;std::cerr<<"SCC "<<component.size()<<"\n";for(U v:component){std::vector<int> cap;U cur=v;while(true){auto n=seen.at(cur);cap.push_back(n.q0);if(n.dist==1)break;cur=n.prev;}std::reverse(cap.begin(),cap.end());caps<<uint64_t(v)<<"\t";for(int x:cap)caps<<x<<",";caps<<"\n";for(auto [w,q]:adj[v])if(std::find(component.begin(),component.end(),w)!=component.end())cf<<uint64_t(v)<<"\t"<<uint64_t(w)<<"\t"<<int(q)<<"\n";}}


 }
 if(found){
  std::vector<int> q;U cur=goal;while(true){auto n=seen.at(cur);q.push_back(n.q0);if(n.dist==1)break;cur=n.prev;}
  std::reverse(q.begin(),q.end());std::cout<<"SAT cap";for(auto a:q)std::cout<<" "<<a;std::cout<<"\n";
 }else std::cout<<(pos==queue.size()?"EXHAUSTED":"UNKNOWN")<<" T="<<T<<" rotation="<<rotation<<" processed="<<pos<<" discovered="<<queue.size()<<" depth="<<last<<"\n";
}

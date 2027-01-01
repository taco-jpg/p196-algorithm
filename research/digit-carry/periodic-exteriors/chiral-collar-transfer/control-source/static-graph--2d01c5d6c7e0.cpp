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
U src,goal;
bool first,found=false;
int dist;
void dfs(int t,int q,int q0,U dst){
 if(found)return;
 if(t==T){
  if(q!=q0)return;
  if(seen.emplace(dst,Node{src,uint8_t(q0),dist+1}).second){queue.push_back(dst);if(dst==goal)found=true;}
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

std::unordered_map<U,Node,Hash> back;
std::vector<U> bqueue;
U meet;size_t bdlimit=1000000;bool bstop=false, bexhaust=false;
void bdfs(int t,int q,int q0,U dst,bool positive){
 if(found||bstop)return;
 if(t==T){
  if(q!=q0)return;
  if(dst==head()&&positive){back.emplace(dst,Node{src,uint8_t(q0),dist+1});meet=dst;found=true;return;}
  if(back.emplace(dst,Node{src,uint8_t(q0),dist+1}).second){bqueue.push_back(dst);if(seen.count(dst)){found=true;meet=dst;}
   if(bqueue.size()>=bdlimit)bstop=true;}
  return;
 }
 int nl=low(src,t),b=high(src,t),h=(q+b)/10,hd=(q+b)%10;
 if(t%4==0&&hd!=delay(src,t))return;
 for(int l=0;l<2;l++){
  if((q+l)/10!=nl)continue;
  int ld=(q+l)%10;
  if(t%4==0){for(int d=0;d<10;d++)bdfs(t+1,ld+d,q0,dst|pack(t,l,h,d),positive&&q>0);}
  else bdfs(t+1,ld+hd,q0,dst|pack(t,l,h,0),positive&&q>0);
 }
}
int main(int argc,char**argv){
 if(argc>1)T=atoi(argv[1]);if(argc>2)rotation=atoi(argv[2]);int fd=argc>3?atoi(argv[3]):4; if(argc>4)bdlimit=atoll(argv[4]);if(argc>5)sec=atoi(argv[5]);
 if(T%12||T>36||rotation<0||rotation>2)return 2;
 auto begin=std::chrono::steady_clock::now();
 U start=head();goal=target();
 src=start;dist=0;first=true;
 for(int q=1;q<=18&&!found;q++)dfs(0,q,q,0);
 size_t pos=0;int last=-1;
 while(!found&&pos<queue.size()){
  src=queue[pos];dist=seen.at(src).dist;if(dist>=fd)break;pos++;first=false;
  if(dist!=last){std::cerr<<"F depth="<<dist<<" processed="<<pos-1<<" discovered="<<queue.size()<<"\n";last=dist;}
  for(int q=0;q<=18&&!found;q++)dfs(0,q,q,0);
 }
 std::cerr<<"F retained="<<seen.size()<<"\n";
 if(found){meet=goal;}else{
  bqueue.push_back(goal);back.emplace(goal,Node{goal,0,0});size_t bp=0;last=-1;
  while(!found&&!bstop&&bp<bqueue.size()){
   src=bqueue[bp++];dist=back.at(src).dist;
   if(dist!=last){std::cerr<<"B depth="<<dist<<" processed="<<bp-1<<" discovered="<<bqueue.size()<<"\n";last=dist;}
   for(int q=0;q<=18&&!found&&!bstop;q++)bdfs(0,q,q,0,true);
   if((bp&15)==0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()>sec){bstop=true;break;}
  }
  bexhaust=(bp==bqueue.size()&&!bstop&&!found);std::cerr<<"B processed="<<bp<<" discovered="<<bqueue.size()<<" complete="<<bexhaust<<"\n";
 }
 if(found){
  std::vector<int> q;U cur=meet;if(cur!=start||seen.count(cur)){while(seen.count(cur)){auto n=seen.at(cur);q.push_back(n.q0);if(n.dist==1)break;cur=n.prev;}std::reverse(q.begin(),q.end());}
  cur=meet;while(cur!=goal){auto n=back.at(cur);q.push_back(n.q0);cur=n.prev;}
  std::cout<<"SAT cap";for(auto a:q)std::cout<<" "<<a;std::cout<<"\n";
 }else std::cout<<(bexhaust?"EXHAUSTED BACKWARD T=":"UNKNOWN T=")<<T<<" rotation="<<rotation<<"\n";
}

// All-width backward transfer graph for a fixed three-advance, 24-clock
// P53/nine -> chiral3 moving collar. Each shift adds a required next-row
// coefficient to the complete cut state; this preserves all seam obligations.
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
struct Node{U right;uint8_t q0;int dist;};
int T=24,shift_index[24],shift_at[3],leftrot=0;
int P[12][4]={{1,1,0,8},{0,1,1,0},{0,0,0,0},{0,1,1,0},{1,0,0,3},{0,1,0,0},{0,0,1,0},{0,1,0,0},{1,0,1,4},{0,0,1,0},{0,1,0,0},{0,0,1,0}};
int L[12][3]={{1,0,9},{0,1,0},{0,1,0},{1,0,0},{0,1,0},{1,0,0},{0,1,0},{1,0,0},{1,0,9},{0,1,0},{1,0,0},{0,1,0}};
int bodyfirst[12]={3,12,5,11,3,6,14,8,18,12,5,11};
int low(U x,int t){return (x>>(2*t))&1;}
int high(U x,int t){return (x>>(2*t+1))&1;}
int delay(U x,int t){return (x>>(48+4*(t/4)))&15;}
int req(U x,int t){return (x>>(72+5*shift_index[t]))&31;}
U pack(int t,int l,int h,int d,int extra){return (U(l)<<(2*t))|(U(h)<<(2*t+1))|((t%4==0)?(U(d)<<(48+4*(t/4))):0)|((shift_index[t]>=0)?(U(extra)<<(72+5*shift_index[t])):0);}
U left(){U p=0;for(int t=0;t<T;t++)p|=pack(t,L[(t+4*leftrot)%12][0],L[(t+4*leftrot)%12][1],L[(t+4*leftrot)%12][2],9);return p;}
U right(){U p=0;int sh=0;for(int t=0;t<T;t++){int ph=(t+4*sh)%12;auto r=P[ph];p|=pack(t,r[1],r[2],r[3],bodyfirst[(ph+1)%12]);if(shift_index[t]>=0)sh++;}return p;}
std::unordered_map<U,Node,Hash> seen;
std::unordered_map<U,Node,Hash> fseen;
U meet;
std::vector<U> queue;
U src,goal;bool found=false,stop=false;size_t limit=1000000;int dist,tstart,qstart;uint64_t edges=0;
void dfs(int k,int q,int q0,U dst){
 if(found||stop)return;
 if(k==T){
  if(q!=qstart)return;
  ++edges;
  if(seen.emplace(dst,Node{src,uint8_t(q0),dist+1}).second){queue.push_back(dst);if(fseen.count(dst)){found=true;meet=dst;}}
  if(queue.size()>=limit)stop=true;
  return;
 }
 int t=(tstart+k)%T;if(t==0)q0=q;
 int nl=low(src,t),b=high(src,t),h=(q+b)/10,hd=(q+b)%10;
 bool sh=shift_index[t]>=0;
 if(t%4==0&&hd!=delay(src,t))return;
 for(int l=0;l<2;l++){
  if((q+l)/10!=nl)continue;
  int ld=(q+l)%10;
  if(t%4==0){for(int d=0;d<10;d++){int e=ld+d;dfs(k+1,sh?req(src,t):e,q0,dst|pack(t,l,h,d,e));}}
  else {int e=ld+hd;dfs(k+1,sh?req(src,t):e,q0,dst|pack(t,l,h,0,e));}
 }
}

std::vector<U> fqueue;
int maxfd=3;size_t flimit=200000;
void fdfs(int k,int q,int q0,U dst){
 if(found||stop)return;
 if(k==T){
  if(q!=qstart)return;
  if(fseen.emplace(dst,Node{src,uint8_t(q0),dist+1}).second){fqueue.push_back(dst);if(dst==right()){found=true;meet=dst;}}
  if(fqueue.size()>=flimit)stop=true;
  return;
 }
 int t=(tstart+k)%T;if(t==0)q0=q;
 int l=low(src,t),h=high(src,t),ld=(q+l)%10,nl=(q+l)/10;
 bool sh=shift_index[t]>=0;
 for(int b=0;b<2;b++){
  if((q+b)/10!=h)continue;
  int hd=(q+b)%10,e=ld+(t%4==0?delay(src,t):hd);
  if(sh){if(e!=req(src,t))continue; if(k==T-1)fdfs(k+1,qstart,q0,dst|pack(t,nl,b,hd,qstart));else for(int qn=0;qn<=18;qn++)fdfs(k+1,qn,q0,dst|pack(t,nl,b,hd,qn));}
  else fdfs(k+1,e,q0,dst|pack(t,nl,b,hd,0));
 }
}
int main(int argc,char**argv){
 if(argc<4)return 2;
 for(int t=0;t<24;t++)shift_index[t]=-1;
 for(int i=0;i<3;i++){shift_at[i]=atoi(argv[i+1]);if(shift_at[i]<0||shift_at[i]>=24||shift_index[shift_at[i]]>=0)return 2;shift_index[shift_at[i]]=i;}
 if(argc>4)limit=atoll(argv[4]);int seconds=argc>5?atoi(argv[5]):10;if(argc>6)maxfd=atoi(argv[6]);if(argc>7)flimit=atoll(argv[7]);if(argc>8)leftrot=atoi(argv[8]);
 auto begin=std::chrono::steady_clock::now();
 U start=right(),end=left();goal=end;
 if(start==end){std::cout<<"SAT collar empty\n";return 0;}
 tstart=(shift_at[0]+1)%T;
 fqueue.push_back(end);fseen.emplace(end,Node{end,0,0});size_t fp=0;int last=-1;
 while(!found&&!stop&&fp<fqueue.size()){
  src=fqueue[fp];dist=fseen.at(src).dist;if(dist>=maxfd)break;fp++;
  if(dist!=last){std::cerr<<"F depth="<<dist<<" processed="<<fp-1<<" discovered="<<fqueue.size()<<"\n";last=dist;}
  for(qstart=0;qstart<=18&&!found&&!stop;qstart++)fdfs(0,qstart,0,0);
  if((fp&255)==0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()>seconds){stop=true;break;}
 }
 std::cerr<<"F processed="<<fp<<" discovered="<<fqueue.size()<<" complete="<<(fp==fqueue.size()&&!stop&&!found)<<"\n";
 if(fp==fqueue.size()&&!stop&&!found){std::cout<<"EXHAUSTED FORWARD\n";return 0;}
 stop=false;queue.push_back(start);seen.emplace(start,Node{start,0,0});size_t pos=0;last=-1;
 while(!found&&!stop&&pos<queue.size()){
  src=queue[pos++];dist=seen.at(src).dist;
  if(dist!=last){std::cerr<<"B depth="<<dist<<" processed="<<pos-1<<" discovered="<<queue.size()<<"\n";last=dist;}
  qstart=req(src,shift_at[0]);dfs(0,qstart,0,0);
  if((pos&255)==0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()>seconds){stop=true;break;}
 }
 if(found){U cur=meet;std::vector<int> q;while(cur!=end){auto n=fseen.at(cur);q.push_back(n.q0);cur=n.right;}std::reverse(q.begin(),q.end());cur=meet;while(cur!=start){auto n=seen.at(cur);q.push_back(n.q0);cur=n.right;}std::cout<<"SAT collar";for(auto x:q)std::cout<<" "<<x;std::cout<<"\n";}
 else std::cout<<(pos==queue.size()&&!stop?"EXHAUSTED":"UNKNOWN")<<" processed="<<pos<<" discovered="<<queue.size()<<" edges="<<edges<<" depth="<<last<<"\n";
}

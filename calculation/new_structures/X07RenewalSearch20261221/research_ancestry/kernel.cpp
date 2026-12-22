#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 const int W=argc>1?atoi(argv[1]):5;
 vector<int> power(W+1,1);
 for(int i=1;i<=W;i++)power[i]=19*power[i-1];
 const int N=power[W];
 vector<array<int,2>> edge(N,{-1,-1});
 vector<int> deg(N), depth(N), todo;
 vector<unsigned char> alive(N,0);
 long long num=0, nedges=0;
 for(int code=0;code<N;code++){
  if(code%19==0)continue;
  alive[code]=1;num++;
  array<int,10> r{},lo{},hi{};
  int z=code,borrow=1;
  for(int i=0;i<W;i++){
   r[i]=z%19-9;z/=19;
   int t=r[i]-borrow;borrow=t<0;lo[i]=t+10*borrow;
  }
  for(int inn=0;inn<2;inn++){
   borrow=inn;
   for(int i=W-1;i>=0;i--){
    int t=-r[i]-borrow;borrow=t<0;hi[i]=t+10*borrow;
   }
   int g=borrow, dest=0;
   for(int i=0;i<W;i++){
    int v=lo[i]-(g?(i?hi[i-1]:8):hi[i]);
    dest+=(v+9)*power[i];
   }
   if(dest%19==0){cerr<<"invalid target"<<endl;return 3;}
   if(inn==1&&dest==edge[code][0])continue;
   edge[code][inn]=dest;deg[dest]++;nedges++;
  }
 }
 for(int i=0;i<N;i++)if(alive[i]&&deg[i]==0)todo.push_back(i);
 size_t head=0;int maxd=0;
 vector<int> hist(1);
 while(head<todo.size()){
  int v=todo[head++];alive[v]=0;
  maxd=max(maxd,depth[v]);
  if((int)hist.size()<=depth[v])hist.resize(depth[v]+1);
  hist[depth[v]]++;
  for(int w:edge[v])if(w>=0){
   depth[w]=max(depth[w],depth[v]+1);
   if(--deg[w]==0)todo.push_back(w);
  }
 }
 vector<int> outer(19);
 vector<int> by2(19*19);
 long long keep=0, exits=0;
 for(int i=0;i<N;i++)if(alive[i]){
  keep++;outer[i%19]++;by2[i%(19*19)]++;
  int z=i,first=0;
  for(int j=0;j<W;j++){int d=z%19-9;z/=19;if(d){first=d;break;}}
  if(first>0)exits++;
 }
 cout<<"width="<<W<<" sources="<<num<<" edges="<<nedges<<" kernel="<<keep<<" potential_exits="<<exits<<" removed="<<todo.size()<<" max_removal_depth="<<maxd<<endl;
 cout<<"hist";for(int x:hist)cout<<" "<<x;cout<<endl;
 cout<<"outer";for(int x:outer)cout<<" "<<x;cout<<endl;
 if(argc>2){ofstream f(argv[2],ios::binary);f.write((char*)alive.data(),alive.size());}
 if(argc>3){ofstream f(argv[3]);for(int i=0;i<19*19;i++)if(by2[i])f<<i%19-9<<' '<<i/19-9<<' '<<by2[i]<<'\n';}
}

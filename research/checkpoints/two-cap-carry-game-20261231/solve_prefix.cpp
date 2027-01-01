// All-width exterior-prefix winning set using original BadWord.
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <cassert>
using namespace std;
struct Edge {uint32_t a,b;};
uint32_t pow19(int n){uint32_t r=1;while(n--)r*=19;return r;}
uint32_t encode(const int*q,int k){uint32_t v=q[0]-1;for(int i=1;i<k;i++)v=v*19+q[i];return v;}
void unpack(uint32_t id,int k,int*q){for(int i=k-1;i>=1;--i){q[i]=id%19;id/=19;}q[0]=id+1;}
bool good(const int*q,int k){bool high=false,other=q[0]!=11;for(int i=0;i<k;i++){high|=q[i]>=10;other|=q[i]!=0&&q[i]!=11;}return high&&other;}
Edge edges(const int*q,int k){int L[8],H[8],r[8],l=0;for(int i=0;i<k;i++){L[i]=(q[i]+l)%10;l=(q[i]+l)/10;}Edge e{};for(int tail=0;tail<2;tail++){int h=tail;for(int i=k-1;i>=0;i--){H[i]=(q[i]+h)%10;h=(q[i]+h)/10;}for(int i=0;i<k;i++)r[i]=L[i]+(h?(i?H[i-1]:1):H[i]);assert(r[0]>=1&&r[0]<=18);(tail?e.b:e.a)=encode(r,k);}return e;}
void solve(int k){uint32_t N=18*pow19(k-1);vector<uint32_t> deg(N+1,0),queue;queue.reserve(N);vector<uint8_t> lose(N,0);vector<Edge> e(N);int q[8];uint64_t distinct=0;for(uint32_t i=0;i<N;i++){unpack(i,k,q);if(!good(q,k)){lose[i]=1;queue.push_back(i);}e[i]=edges(q,k);deg[e[i].a+1]++;if(e[i].b!=e[i].a){deg[e[i].b+1]++;distinct++;}}auto initial=queue.size();for(uint32_t i=1;i<=N;i++)deg[i]+=deg[i-1];vector<uint32_t> rev(deg[N]);{vector<uint32_t> pos(deg);for(uint32_t i=0;i<N;i++){rev[pos[e[i].a]++]=i;if(e[i].b!=e[i].a)rev[pos[e[i].b]++]=i;}}vector<Edge>().swap(e);uint32_t depth=0;size_t pos=0,end=queue.size();while(pos<queue.size()){auto u=queue[pos++];for(uint32_t j=deg[u];j<deg[u+1];j++){auto p=rev[j];if(!lose[p]){lose[p]=1;queue.push_back(p);}}if(pos==end){if(pos<queue.size())depth++;end=queue.size();}}cout<<"k="<<k<<" states="<<N<<" initialBad="<<initial<<" distinctDoubleEdges="<<distinct<<" losing="<<queue.size()<<" winning="<<N-queue.size()<<" maxRank="<<depth<<endl;if(queue.size()<N){for(uint32_t i=0;i<N;i++)if(!lose[i]){unpack(i,k,q);cout<<"winner:";for(int j=0;j<k;j++)cout<<" "<<q[j];cout<<endl;break;}}}
int main(int argc,char**argv){int max=argc>1?atoi(argv[1]):5;if(max<1||max>6)return 1;for(int k=1;k<=max;k++)solve(k);}

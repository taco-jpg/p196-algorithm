#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
struct Node{int m;array<int,4>w;int head;int dest[38];int l,h,B;};
vector<Node> live;
struct State{int id;string q;bool operator==(const State&x)const{return id==x.id&&q==x.q;}};
void load(){int n;cin>>n;for(int i=0;i<n;i++){Node z;cin>>z.m;for(int &x:z.w)cin>>x;cin>>z.head;for(int &v:z.dest)cin>>v;int p=4;z.l=z.h=-1;for(int j=1;j<=p;j++)if(z.w[p-j]!=9){z.l=z.w[p-j]>9;break;}for(int j=0;j<p;j++)if(z.w[j]!=9){z.h=z.w[j]>9;break;}if(z.l<0||z.h<0)abort();int h=z.h;for(int j=3;j>=0;j--){int v=z.w[j]+h;if(j==3)z.B=v%10;h=v/10;}if(h!=z.h)abort();live.push_back(z);}}
bool step(State &s){auto &z=live[s.id];int n=s.q.size();if(s.q[0]!=z.head)abort();string a(n,0),b(n,0);int l=0,h=z.h;for(int j=0;j<n;j++){int v=s.q[j]+l;l=v/10;a[j]=v%10;}if(l!=z.l)return false;for(int j=n-1;j>=0;j--){int v=s.q[j]+h;h=v/10;b[j]=v%10;}int g=h;if(g&&b[n-1]!=z.B)return false;int d=z.dest[g*19+a[0]+(g?1:b[0])];if(d<0)return false;for(int j=0;j<n;j++)s.q[j]=a[j]+(g?(j?b[j-1]:1):b[j]);s.id=d;if(s.q[0]!=live[d].head)abort();return true;}
uint64_t seeds=0,steps=0,dead=0,horiz=0;int best=0;const int H=400;
void print(State s){cout<<"node "<<s.id<<" m "<<live[s.id].m<<" w ";for(int x:live[s.id].w)cout<<x<<",";cout<<" cap ";for(unsigned char x:s.q)cout<<int(x)<<",";cout<<endl;}
bool probe(State s){seeds++;vector<State> seen;seen.reserve(40);for(int t=0;t<H;t++){auto i=find(seen.begin(),seen.end(),s);if(i!=seen.end()){cout<<"CANDIDATE cycle "<<(seen.end()-i)<<" after "<<t<<" steps\n";for(;i!=seen.end();++i)print(*i);return true;}seen.push_back(s);best=max(best,t);if(!step(s)){dead++;return false;}steps++;}horiz++;return false;}
int main(int argc,char**argv){load();int maxa=argc>1?atoi(argv[1]):4;int trials=argc>2?atoi(argv[2]):100000;for(int a=1;a<=maxa;a++){seeds=steps=dead=horiz=best=0;uint64_t max=1;for(int j=1;j<a;j++)max*=19;for(int i=0;i<(int)live.size();i++)for(uint64_t k=0;k<max;k++){State s{i,string(a,0)};s.q[0]=live[i].head;uint64_t t=k;for(int j=1;j<a;j++){s.q[j]=t%19;t/=19;}if(probe(s))return 0;}cout<<"exhaustive a="<<a<<" seeds="<<seeds<<" steps="<<steps<<" dead="<<dead<<" horizon="<<horiz<<" max="<<best<<endl;}
 mt19937_64 rng(1961231);for(int a=maxa+1;a<=30;a++){seeds=steps=dead=horiz=best=0;for(int trial=0;trial<trials;trial++){int i=rng()%live.size();State s{i,string(a,0)};s.q[0]=live[i].head;for(int j=1;j<a;j++)s.q[j]=rng()%19;if(probe(s))return 0;}cout<<"sample a="<<a<<" seeds="<<seeds<<" steps="<<steps<<" dead="<<dead<<" horizon="<<horiz<<" max="<<best<<endl;}}
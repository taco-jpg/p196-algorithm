// Fixed-calendar folded carry-history graph, raw-18 or raw-0 unrestricted target.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=__uint128_t;
struct Hash{size_t operator()(U x)const{return uint64_t(x)^(uint64_t(x>>64)*0x9e3779b97f4a7c15ULL);}};
struct Pred{U parent;U qs;};
struct Graph{int P;U limit;int stock;vector<int> g,l,h,z;U target,root;vector<pair<U,U>> edges;bool first=false;
 Graph(string f,U lim,int s):P(f.size()),limit(lim),stock(s),g(P),l(P),h(P),z(P){assert(P<=21);assert(s==0||s==18);target=root=0;for(int t=0;t<P;t++){g[t]=f[t]=='1';root|=U((g[t]<<1)+(g[t]?4:0))<<(6*t);if(stock==18)target|=U(3+(g[t]?36:0))<<(6*t);}}
 void dfs(int t,int q,int q0,U next,U qs){if(t==P){if(q==q0)edges.emplace_back(next,qs);return;}if(first&&q==0)return;int u=(q+l[t])/10,a=(q+l[t])%10;for(int b=0;b<=1;b++){if((q+b)/10!=h[t])continue;int B=(q+b)%10;int v=a+(g[t]?z[t]:B);int st=u+2*b+(g[t]?4*B:0);dfs(t+1,v,q0,next|(U(st)<<(6*t)),qs|(U(q)<<(5*t)));}}
 vector<pair<U,U>>& successors(U s,bool f){first=f;for(int t=0;t<P;t++){int v=(s>>(6*t))&63;l[t]=v&1;h[t]=(v>>1)&1;z[t]=v>>2;}edges.clear();for(int q=0;q<=18;q++)dfs(0,q,q,0,0);return edges;}
 bool run(string f){unordered_map<U,Pred,Hash> pre;vector<U> queue;for(auto [s,q]:successors(root,true))if(!pre.count(s)){pre.emplace(s,Pred{(~U(0)),q});queue.push_back(s);}size_t at=0;while(at<queue.size()&&pre.size()<limit&&!pre.count(target)){auto s=queue[at++];for(auto [v,q]:successors(s,false))if(!pre.count(v)){pre.emplace(v,Pred{s,q});queue.push_back(v);}}bool ok=pre.count(target);cout<<f<<" reached="<<pre.size()<<" processed="<<at<<" status="<<(ok?"FOUND":at==queue.size()?"EXHAUSTED":"LIMIT")<<endl;if(ok){vector<U> cols;for(U s=target;s!=(~U(0));s=pre.at(s).parent)cols.push_back(pre.at(s).qs);reverse(cols.begin(),cols.end());cout<<"prefix width="<<cols.size()<<"\n";for(int t=0;t<P;t++){cout<<"t="<<t<<" g="<<g[t]<<" q=";for(auto c:cols)cout<<int((c>>(5*t))&31)<<",";cout<<" stock="<<stock<<"\n";}return true;}return false;}};
int main(int argc,char**argv){int lo=argc>1?stoi(argv[1]):2,hi=argc>2?stoi(argv[2]):8;U lim=argc>3?stoull(argv[3]):500000;int maxG=argc>4?stoi(argv[4]):3;int stock=argc>5?stoi(argv[5]):18;assert(lo>=1&&hi<=21);for(int P=lo;P<=hi;P++)for(int m=1;m<(1<<P);m++){int ng=__builtin_popcount((unsigned)m);if(ng>maxG)continue;string f;for(int t=0;t<P;t++)f+=((m>>t)&1)?'1':'0';bool canon=true;for(int t=1;t<P;t++)if(f<f.substr(t)+f.substr(0,t)){canon=false;break;}if(!canon)continue;Graph a(f,lim,stock);if(a.run(f))return 0;}return 0;}

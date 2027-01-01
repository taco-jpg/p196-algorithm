// Exact folded reverse-add scout. Exploratory, not Lean evidence.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long;
using Run=pair<int,I>;using R=vector<Run>;
struct State{R r;int z=-1;};
void add(R &r,int q,I n=1){if(!n)return;if(!r.empty()&&r.back().first==q)r.back().second+=n;else r.emplace_back(q,n);}
State step(const State &s){R e; e.reserve(s.r.size()*2+5);int c=0;I L=0;auto f=[&](int q,I n){int x=q+c,nc=x/10;add(e,x%10);add(e,(q+nc)%10,n-1);c=nc;L+=n;};for(auto [q,n]:s.r)f(q,n);if(s.z>=0)f(s.z,1);for(auto it=s.r.rbegin();it!=s.r.rend();++it)f(it->first,it->second);if(c){add(e,c);++L;}int i=0,j=(int)e.size()-1;I a=e[i].second,b=e[j].second,m=L/2;State t; t.r.reserve(s.r.size()+8);while(m){I h=min({a,b,m});add(t.r,e[i].first+e[j].first,h);a-=h;b-=h;m-=h;if(!a&&++i<(int)e.size())a=e[i].second;if(!b&&--j>=0)b=e[j].second;}if(L%2)t.z=e[i].first*2;return t;}
bool good(const State&s){bool h=false,b=false;for(auto [q,n]:s.r){h|=q>9;b|=q!=0&&q!=11;}return h&&b;}
string sig(const State&s){string a;a.reserve(s.r.size()+1);a.push_back(char(s.z+1));for(auto [q,n]:s.r)a.push_back(char(q));return a;}
void print(const State&s){cout<<"[";bool first=true;for(auto[q,n]:s.r){if(!first)cout<<",";first=false;cout<<"["<<q<<","<<n<<"]";}cout<<"],"<<s.z;}
vector<int>P={10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9};
vector<int>W={6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8};
State entry(I m,I n,I a,I b,int z=-1,int off=0){State s;for(int q:P)add(s.r,q);add(s.r,9,m);for(int q:W)add(s.r,q);add(s.r,18,a);for(auto it=W.rbegin();it!=W.rend();++it)add(s.r,*it);add(s.r,9,n);for(int q:W)add(s.r,18-q);add(s.r,0,b);s.z=z;return s;}
mt19937_64 rng(19620261231ULL);
long long steps=0,repeat_count=0,positive=0,unsafe=0;
void scan(State cur,int H,string tag){unordered_map<string,vector<pair<int,State>>> seen;for(int t=0;t<=H;t++){if(!good(cur)){unsafe++;break;}auto k=sig(cur);auto &h=seen[k];if(!h.empty())repeat_count++;for(auto &[p,x]:h){bool a=true,b=false;for(size_t i=0;i<x.r.size();i++){I d=cur.r[i].second-x.r[i].second;a&=d>=0;b|=d>0;}if(a&&b){positive++;cout<<"CANDIDATE "<<tag<<" "<<p<<" "<<t<<" ";print(x);cout<<" ";print(cur);cout<<endl;return;}}if(h.size()>=3)h.erase(h.begin()+1);h.emplace_back(t,cur);cur=step(cur);steps++;}}
int main(){// Mixed contact residues + variable stock phases.
for(int a=1;a<=12;a++)for(int b=1;b<=10;b++)for(int d:{-4,0,4}){int m=15,n=15+d;scan(entry(m,n,a,b),450,"contact:"+to_string(m)+","+to_string(n)+","+to_string(a)+","+to_string(b));}
cout<<"MIXED_DONE steps="<<steps<<" repeats="<<repeat_count<<" candidates="<<positive<<" unsafe="<<unsafe<<endl;
// Cap+stocks+short random defects. Large runs avoid any long-width expansion.
for(int j=0;j<4500;j++){State s; if(j%2==0){for(int q:P)add(s.r,q);}else{int k=1+rng()%10;for(int i=0;i<k;i++)add(s.r,i==0?1+rng()%18:rng()%19);}int count=1+rng()%4;for(int i=0;i<count;i++){int pool[]={0,9,18};add(s.r,pool[rng()%3],10+rng()%100);int k=rng()%11;for(int z=0;z<k;z++)add(s.r,rng()%19);}s.z=(rng()%2)?-1:2*(rng()%10);scan(s,250,"random:"+to_string(j));}
cout<<"ALL_DONE steps="<<steps<<" repeats="<<repeat_count<<" candidates="<<positive<<" unsafe="<<unsafe<<endl;}

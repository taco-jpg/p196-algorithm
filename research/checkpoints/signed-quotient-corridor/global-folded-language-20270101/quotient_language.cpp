// Exact whole-word folded-quotient language: no local-prefix relaxation.
// C++17. Each pair symbol is 10*low+high; terminal bit 0 is even center,
// bits 1..10 are the ten possible odd center digits. See companion proof.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <numeric>
#include <queue>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t; using Row=array<int,100>;
static U mix(U x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
struct VH{size_t operator()(const vector<U>&a)const{U h=mix(a.size());for(auto x:a)h=mix(h^x);return h;}};
struct DFA{vector<Row> e;vector<unsigned> ac;int root=0;};
static int bfloor(int x){assert(x>=-10&&x<=19);return (x+10)/10-1;}
static int carry(int a,int b,int c){return (a+b+c)/10;}
static bool validtop(int top,int c){return top+c>=1&&top+c<=9;}
struct L0 {int lp,hp,cl,f0,f1,charge,top,first;};
static int enc0(L0 s){int x=s.lp;x=x*10+s.hp;x=x*2+s.cl;x=x*2+s.f0;x=x*2+s.f1;x=x*2+s.charge;x=x*10+s.top;return x*2+s.first;}
static L0 dec0(int x){L0 s; s.first=x%2;x/=2;s.top=x%10;x/=10;s.charge=x%2;x/=2;s.f1=x%2;x/=2;s.f0=x%2;x/=2;s.cl=x%2;x/=2;s.hp=x%10;x/=10;s.lp=x;return s;}
static unsigned term0(L0 s){if(s.first)return 0;unsigned out=0;int c=carry(s.hp,s.lp,s.cl);if(validtop(s.top,c?s.f1:s.f0)&&(s.charge||s.hp+s.lp>=10))out|=1;for(int a=0;a<10;a++){int t=carry(a,s.lp,s.cl),u=carry(s.hp,a,t);if(validtop(s.top,u?s.f1:s.f0)&&(s.charge||a+s.lp>=10||s.hp+a>=10))out|=1u<<(a+1);}return out;}
static DFA make0(){DFA d;unordered_map<int,int> id;vector<int> keys;auto put=[&](L0 s){int k=enc0(s);auto it=id.find(k);if(it!=id.end())return it->second;int i=keys.size();id[k]=i;keys.push_back(k);return i;};put({0,0,0,0,1,0,0,1});for(size_t i=0;i<keys.size();i++){L0 s=dec0(keys[i]);Row r;for(int x=0;x<100;x++){int a=x/10,b=x%10;if(s.first)r[x]=put({a,b,0,0,1,0,b,0});else{int p=carry(s.hp,b,0),q=carry(s.hp,b,1);r[x]=put({a,b,carry(a,s.lp,s.cl),p?s.f1:s.f0,q?s.f1:s.f0,s.charge||a+s.lp>=10||s.hp+b>=10,s.top,0});}}d.e.push_back(r);d.ac.push_back(term0(s));}return d;}
// Minimize with complete exact signature comparisons (hash only accelerates).
static DFA minimize(const DFA&d){int n=d.e.size();vector<int> g(n),h(n);map<unsigned,int> masks;for(int i=0;i<n;i++){auto p=masks.emplace(d.ac[i],masks.size());g[i]=p.first->second;}int old=masks.size();while(true){unordered_map<U,vector<int>> tab;vector<int> reps;tab.reserve(n);for(int i=0;i<n;i++){U key=mix(d.ac[i]);for(int x:d.e[i])key=mix(key^g[x]);auto &list=tab[key];int hit=-1;for(int j:list){int z=reps[j];if(d.ac[z]!=d.ac[i])continue;bool eq=true;for(int k=0;k<100;k++)if(g[d.e[z][k]]!=g[d.e[i][k]]){eq=false;break;}if(eq){hit=j;break;}}if(hit<0){hit=reps.size();reps.push_back(i);list.push_back(hit);}h[i]=hit;}g.swap(h);int k=reps.size();if(k==old){DFA a;a.root=g[d.root];a.e.resize(k);a.ac.resize(k);for(int i=0;i<k;i++){int j=reps[i];a.ac[i]=d.ac[j];for(int x=0;x<100;x++)a.e[i][x]=g[d.e[j][x]];}return a;}old=k;}}
static vector<char> live(const DFA&d){int n=d.e.size();vector<vector<int>> rev(n);for(int i=0;i<n;i++){Row r=d.e[i];sort(r.begin(),r.end());for(auto it=r.begin();it!=r.end();++it)if(it==r.begin()||*it!=*(it-1))rev[*it].push_back(i);}vector<char> a(n);vector<int> q;for(int i=0;i<n;i++)if(d.ac[i]){a[i]=1;q.push_back(i);}for(size_t i=0;i<q.size();i++)for(int x:rev[q[i]])if(!a[x]){a[x]=1;q.push_back(x);}return a;}
// The source arithmetic state at a cut. ct is multiplication carry c_(j+2),
// bh is signed carry b_(j+1). pending is the high output digit withheld for
// the one-column growth shift. Both source and output use TRUE product width.
struct S{int lp,hp,cl,ct,bl,bh,g,pending,ch,first;};
static int enc(S s){int x=s.lp;x=x*10+s.hp;x=x*2+s.cl;x=x*2+s.ct;x=x*3+s.bl+1;x=x*3+s.bh+1;x=x*2+s.g;x=x*10+s.pending;x=x*2+s.ch;return x*2+s.first;}
static S dec(int x){S s;s.first=x%2;x/=2;s.ch=x%2;x/=2;s.pending=x%10;x/=10;s.g=x%2;x/=2;s.bh=x%3-1;x/=3;s.bl=x%3-1;x/=3;s.ct=x%2;x/=2;s.cl=x%2;x/=2;s.hp=x%10;x/=10;s.lp=x;return s;}
struct Edge{int next;unsigned char out;};
using TRow=array<vector<Edge>,100>;
static vector<unique_ptr<TRow>> cache(288000);
static const TRow& trow(int key){assert(key>=0&&key<(int)cache.size());if(cache[key])return *cache[key];auto p=make_unique<TRow>();S s=dec(key);for(int x=0;x<100;x++){int a=x/10,h=x%10,q=a+h,cl=carry(a,s.lp,s.cl);for(int ch=0;ch<=1;ch++){if(carry(s.hp,h,ch)!=s.ct)continue;if(s.first&&!validtop(h,ch))continue;int r=q-9*ch+s.bl,bl=bfloor(r),dl=r-10*bl;for(int bh=-1;bh<=1;bh++){int z=q-9*cl+bh;if(bfloor(z)!=s.bh||bl+bh<0)continue;int dh=z-10*s.bh;S t{a,h,cl,ch,bl,bh,s.g,s.g?dh:0,s.ch||cl||ch,0};(*p)[x].push_back({enc(t),(unsigned char)(10*dl+(s.g?s.pending:dh))});}}}cache[key]=move(p);return *cache[key];}
static vector<int> roots(){return {enc({0,0,0,0,0,0,0,0,0,1}),enc({0,0,0,0,0,0,1,0,0,1}),enc({0,0,0,0,0,1,1,1,0,1})};}
static unsigned term(S s,const DFA&d,int p){if(s.first)return 0;unsigned a=0;if(s.ch&&s.bl==s.bh&&carry(s.hp,s.lp,s.cl)==s.ct){int bit=s.g?s.pending+1:0;if(d.ac[p]&(1u<<bit))a|=1;}for(int x=0;x<10;x++){int cl=carry(x,s.lp,s.cl);if(carry(s.hp,x,cl)!=s.ct)continue;if(!(s.ch||cl))continue;int r=2*x-9*cl+s.bl,b=bfloor(r),y=r-10*b;if(b!=s.bh)continue;if(!s.g){if(d.ac[p]&(1u<<(y+1)))a|=1u<<(x+1);}else{int z=d.e[p][10*y+s.pending];if(d.ac[z]&1)a|=1u<<(x+1);}}return a;}
static U prod(int s,int p){return (U(s)<<32)|unsigned(p);}
struct Limit{};
static DFA pre(const DFA&d,size_t cap){auto good=live(d);DFA out;unordered_map<vector<U>,int,VH> tab;vector<const vector<U>*> subs;tab.reserve(min(cap,size_t(500000)));size_t maxsub=0,total=0;auto put=[&](vector<U>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());auto it=tab.find(v);if(it!=tab.end())return it->second;if(subs.size()>=cap)throw Limit{};int id=subs.size();maxsub=max(maxsub,v.size());total+=v.size();auto p=tab.emplace(move(v),id);subs.push_back(&p.first->first);return id;};vector<U> root;if(good[d.root])for(int s:roots())root.push_back(prod(s,d.root));put(root);for(size_t i=0;i<subs.size();i++){const auto &sub=*subs[i];unsigned mask=0;for(U k:sub)mask|=term(dec(k>>32),d,unsigned(k));Row row;for(int x=0;x<100;x++){vector<U> v;for(U k:sub){int p=unsigned(k);for(auto e:trow(k>>32)[x]){int q=d.e[p][e.out];if(good[q])v.push_back(prod(e.next,q));}}row[x]=put(v);}out.e.push_back(row);out.ac.push_back(mask);if(i%10000==0&&i)cerr<<"  processed "<<i<<" discovered "<<subs.size()<<" max subset "<<maxsub<<"\n";}cerr<<"  raw "<<subs.size()<<" max subset "<<maxsub<<" total subset entries "<<total<<"\n";return out;}
static string shortest(const DFA&d){vector<int> par(d.e.size(),-2),sym(d.e.size());vector<int> q{d.root};par[d.root]=-1;for(size_t i=0;i<q.size();i++){int s=q[i];if(d.ac[s]){int bit=__builtin_ctz(d.ac[s]);vector<int> word;while(par[s]>=0){word.push_back(sym[s]);s=par[s];}reverse(word.begin(),word.end());string lo,hi;for(int x:word){lo+=char('0'+x/10);hi+=char('0'+x%10);}reverse(lo.begin(),lo.end());string w=hi+(bit?string(1,char('0'+bit-1)):string())+lo;size_t j=w.find_first_not_of('0');return j==string::npos?"0":w.substr(j);}for(int x=0;x<100;x++){int t=d.e[s][x];if(par[t]==-2){par[t]=s;sym[t]=x;q.push_back(t);}}}return "EMPTY";}
static bool equiv(const DFA&a,const DFA&b){set<pair<int,int>> seen;vector<pair<int,int>> q{{a.root,b.root}};seen.insert(q[0]);for(size_t i=0;i<q.size();i++){auto [x,y]=q[i];if(a.ac[x]!=b.ac[y])return false;for(int k=0;k<100;k++){pair<int,int> z={a.e[x][k],b.e[y][k]};if(seen.insert(z).second)q.push_back(z);}}return true;}
static void save(const DFA&d,const string&path){ofstream f(path,ios::binary);uint32_t n=d.e.size(),r=d.root;f.write((char*)&n,4);f.write((char*)&r,4);for(size_t i=0;i<d.e.size();i++){uint32_t a=d.ac[i];f.write((char*)&a,4);f.write((char*)d.e[i].data(),400);}}
int main(int argc,char**argv){int depth=argc>1?stoi(argv[1]):4;size_t cap=argc>2?stoul(argv[2]):500000;string dir=argc>3?argv[3]:".";DFA d=minimize(make0());cout<<"L0 "<<d.e.size()<<" states shortest "<<shortest(d)<<endl;save(d,dir+"/L0.bin");for(int i=1;i<=depth;i++){cerr<<"building L"<<i<<"\n";try{auto p=pre(d,cap);auto z=minimize(p);cout<<"L"<<i<<" raw "<<p.e.size()<<" minimized "<<z.e.size()<<" shortest "<<shortest(z)<<endl;save(z,dir+"/L"+to_string(i)+".bin");if(shortest(z)=="EMPTY"){cout<<"EMPTY: no global corridor orbit\n";break;}if(equiv(d,z)){cout<<"FIXED POINT: actual corridor seed "<<shortest(z)<<"\n";break;}d=move(z);}catch(Limit&){cout<<"L"<<i<<" cap "<<cap<<"; incomplete, no emptiness/equivalence claim\n";break;}}}

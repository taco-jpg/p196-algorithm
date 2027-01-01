#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using U=uint64_t;
constexpr int M=16,S=40,R=9,A=22;
int cat(int q){return q==0?0:q==11?1:q<=9?2:3;}
int flag(int q){return 1<<cat(q);}
int state(int l,int h,int d){return (l*2+h)*10+d;}
int L(int s){return s/20;}int H(int s){return s/10%2;}int D(int s){return s%10;}
int mod(int a,int m){a%=m;return a<0?a+m:a;}
int alt(const vector<int>&q){int v=0;for(size_t i=0;i<q.size();i++)v+=(i%2?-1:1)*q[i];return mod(v,11);}
struct Edge{int next,out;};
vector<Edge> edges(int g,int s,int q){vector<Edge> v;int lo=(q+L(s))%10,l=(q+L(s))/10;for(int h=0;h<2;h++)if((q+h)/10==H(s)){int hi=(q+h)%10;v.push_back({state(l,h,g?hi:0),lo+(g?D(s):hi)});}return v;}
int pw(int n){int r=1;while(n--)r*=19;return r;}
vector<int> decode(int n,int len){vector<int> q(len);for(int i=len-1;i>=0;i--){q[i]=n%19;n/=19;}return q;}
int encode(const vector<int>& q){int n=0;for(int x:q)n=n*19+x;return n;}
int mask(const vector<int>&q){int r=0;for(int x:q)r|=flag(x);return r;}
struct HPath{int g,s,out;};struct CPath{int out,add;};
struct Game{
 int h,k,nh,nc,minGap;U N;
 vector<vector<HPath>> heads;
 vector<array<vector<CPath>,S>> cents[2];
 // use a vector to keep the large arrays off the stack.
 // alt index 0..21 = parity*11 + alt, 22 = unconstrained.
 vector<vector<pair<int,int>>> gap;
 vector<uint8_t> alive;
 vector<pair<int,int>>& get(int g,int s,int m,int r,int a){return gap[((((g*S+s)*M+m)*R+r)*(A+1)+a)];}
 Game(int h_,int k_,int mg):h(h_),k(k_),nh(pw(h)),nc(11*pw(k)),minGap(mg),N(U(nh)*nc*M),heads(nh),gap(2*S*M*R*(A+1)){for(auto& v:cents)v.resize(nc);}
 void init(){
  vector<Edge> cached[2][S][19];for(int g=0;g<2;g++)for(int s=0;s<S;s++)for(int q=0;q<19;q++)cached[g][s][q]=edges(g,s,q);
  int aNext[A][19];for(int a=0;a<A;a++)for(int q=0;q<19;q++)aNext[a][q]=(1-a/11)*11+mod(a%11+(a/11?-q:q),11);
  for(int g=0;g<2;g++)for(int start=0;start<S;start++){
   if(!g&&D(start))continue;
   vector<uint8_t> seen(S*M*M*R*A);vector<int> work;
   auto ins=[&](int s,int a,int b,int r,int t){int n=(((s*M+a)*M+b)*R+r)*A+t;if(!seen[n]){seen[n]=1;work.push_back(n);}};ins(start,0,0,0,0);
   auto advance=[&](int x){int t=x%A;x/=A;int r=x%R;x/=R;int b=x%M,a=x/M%M,s=x/M/M;for(int q=0;q<=18;q++)for(auto e:cached[g][s][q])ins(e.next,a|flag(q),b|flag(e.out),(r+q)%9,aNext[t][q]);};
   for(int i=0;i<minGap;i++){auto old=move(work);work.clear();fill(seen.begin(),seen.end(),0);for(int x:old)advance(x);sort(old.begin(),old.end());auto cur=work;sort(cur.begin(),cur.end());if(old==cur)break;}
   for(size_t i=0;i<work.size();i++){int x=work[i],t=x%A;x/=A;int r=x%R;x/=R;int b=x%M,a=x/M%M,s=x/M/M;if(a){get(g,start,a,r,t).push_back({s,b});get(g,start,a,r,A).push_back({s,b});}advance(work[i]);}
   for(int a=1;a<M;a++)for(int r=0;r<R;r++){auto &v=get(g,start,a,r,A);sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
  }
  for(int a=0;a<nh;a++){auto q=decode(a,h);if(!q[0])continue;for(int g=0;g<2;g++){
   vector<pair<int,int>> p={{state(0,g,g?1:0),0}};for(int x:q){vector<pair<int,int>>p2;for(auto [s,o]:p)for(auto e:edges(g,s,x))p2.push_back({e.next,o*19+e.out});p.swap(p2);}for(auto [s,o]:p)heads[a].push_back({g,s,o});}}
  for(int b=0;b<nc;b++){auto q=decode(b/11,k);int d=b%11;for(int g=0;g<2;g++)for(int s=0;s<S;s++){
   if(!g&&D(s))continue;vector<pair<int,vector<int>>>p={{s,{}}};for(int x:q){vector<pair<int,vector<int>>>p2;for(auto [ss,o]:p)for(auto e:edges(g,ss,x)){auto v=o;v.push_back(e.out);p2.push_back({e.next,v});}p.swap(p2);}for(auto [ss,o]:p){int d2=10,extra=0;if(d==10){if(L(ss)!=H(ss))continue;if(g)d2=D(ss);}else{int v=2*d+L(ss);if(v/10!=H(ss))continue;if(g){o.push_back(v%10+D(ss));extra=flag(o.front());o.erase(o.begin());}else d2=v%10;}cents[g][b][s].push_back({11*encode(o)+d2,extra});}
  }}
 }
 U idx(int a,int b,int m){return (U(a)*nc+b)*M+m;}
 void run(){init();vector<int>hf(nh),cf(nc),hr(nh),cr(nc),ha(nh),ca(nc);for(int a=0;a<nh;a++){auto q=decode(a,h);hf[a]=mask(q);ha[a]=alt(q);for(int x:q)hr[a]=(hr[a]+x)%9;}for(int b=0;b<nc;b++){auto q=decode(b/11,k);cf[b]=mask(q)|((b%11!=10)?flag(2*(b%11)):0);for(int x:q)cr[b]=(cr[b]+x)%9;if(b%11!=10){cr[b]=(cr[b]+b%11)%9;q.push_back(b%11);}ca[b]=alt(q);}
  auto altKeys=[&](int a,int b){if(b%11==10)return vector<int>{A};int sign=h%2?-1:1;return vector<int>{mod(-sign*ha[a]-ca[b],11),11+mod(-sign*ha[a]+ca[b],11)};};
  auto safe=[&](int a,int b,int m,const vector<uint8_t>* old){int all=hf[a]|cf[b]|m,r=(18-hr[a]-cr[b])%9;bool has=false;auto keys=altKeys(a,b);for(auto hp:heads[a])for(int t:keys)for(auto [s,mo]:get(hp.g,hp.s,m,r,t))for(auto cp:cents[hp.g][b][s]){has=true;if(!old){if((!hp.g&&!(all&10))||(hp.g&&!(all&12)))return false;}else if(!(*old)[idx(hp.out,cp.out,mo|cp.add)])return false;}return has;};
  alive.assign(N,0);U n=0;for(int a=0;a<nh;a++)if(!heads[a].empty())for(int b=0;b<nc;b++)for(int m=1;m<M;m++)if(safe(a,b,m,nullptr)){alive[idx(a,b,m)]=1;n++;}
  cout<<"h="<<h<<" k="<<k<<" minGap="<<minGap<<" N="<<N<<" initial="<<n<<endl;int r=0;while(n){auto old=alive;U kill=0;for(U id=0;id<N;id++)if(old[id]){int m=id%M,b=id/M%nc,a=id/M/nc;if(!safe(a,b,m,&old)){alive[id]=0;kill++;}}
   n-=kill;cout<<" round="<<++r<<" killed="<<kill<<" remain="<<n<<endl;if(!kill){for(U id=0;id<N;id++)if(alive[id]){cout<<" first="<<id/M/nc<<","<<id/M%nc<<","<<id%M<<endl;break;}break;}}
 }
};
int main(int argc,char**argv){if(argc!=4)return 1;Game(atoi(argv[1]),atoi(argv[2]),atoi(argv[3])).run();}

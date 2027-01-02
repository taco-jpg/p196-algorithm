#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int T; const int H[]={5,10,1,2},G[]={0,1,0,0};
struct Cut{uint32_t l,h,b;bool operator==(const Cut&x)const{return l==x.l&&h==x.h&&b==x.b;}};
struct Hash{size_t operator()(Cut x)const{return U(x.l)*0x9e3779b185ebca87ULL ^ U(x.h)*0xc2b2ae3d27d4eb4fULL ^ U(x.b)*0x165667b19e3779f9ULL;}};
struct Prev{Cut p;int q;bool first;};
unordered_map<Cut,Prev,Hash>seen;vector<Cut> cur,nxt;int L[32],O[32],B[32],q0;Cut src;bool first;size_t limit=3000000;bool stopped=false;
void dfs(int t,int q,Cut z){
 if(stopped)return;
 if(t==T){if(q!=q0)return;if(seen.emplace(z,Prev{src,q0,first}).second){nxt.push_back(z);if(seen.size()>=limit)stopped=true;}return;}
 if(first&&q!=H[t%4])return;
 int a=(q+L[t])%10,ll=(q+L[t])/10;
 for(int h=0;h<=1;h++){int x=q+h;if(x/10!=O[t])continue;int d=x%10,v=a+(G[t%4]?B[t]:d);dfs(t+1,v,{z.l|(uint32_t(ll)<<t),z.h|(uint32_t(h)<<t),z.b|(G[t%4]?uint32_t(d)<<(4*(t/4)):0)});}
}
void expand(Cut s,bool f){src=s;first=f;for(int t=0;t<T;t++){L[t]=(s.l>>t)&1;O[t]=(s.h>>t)&1;B[t]=(t%4==1)?(s.b>>(4*(t/4)))&15:0;}for(q0=f?5:0;q0<=(f?5:18);q0++)dfs(0,q0,{0,0,0});}
bool opp(Cut z){uint32_t a=z.l,mask=T==32?UINT32_MAX:(1u<<T)-1,b=0;for(int t=0;t<T;t++)if(G[t%4])b|=(9u*((a>>t)&1))<<(4*(t/4));return z.h==(mask^a)&&z.b==b;}
int main(int argc,char**argv){T=atoi(argv[1]);assert(T>0&&T<=32&&T%4==0);uint32_t w=0,b=0;for(int t=0;t<T;t++)if(G[t%4]){w|=1u<<t;b|=1u<<(4*(t/4));}expand({0,w,b},true);cur.swap(nxt);cerr<<T<<" depth 1 "<<cur.size()<<" "<<seen.size()<<endl;for(int k=2;!cur.empty()&&!stopped;k++){nxt.clear();for(Cut s:cur){expand(s,false);if(stopped)break;}cerr<<T<<" depth "<<k<<" "<<nxt.size()<<" "<<seen.size()<<endl;cur.swap(nxt);}int cnt=0;for(auto&kv:seen)if(opp(kv.first)){cnt++;Cut s=kv.first;cout<<"OPP ";for(int t=0;t<T;t++)cout<<((s.l>>t)&1);cout<<" ";vector<int>v;while(true){auto p=seen.at(s);v.push_back(p.q);if(p.first)break;s=p.p;}reverse(v.begin(),v.end());for(auto q:v)cout<<q<<",";cout<<endl;}cout<<T<<" "<<(stopped?"LIMIT":"EXHAUSTED")<<" "<<seen.size()<<" "<<cnt<<endl;}

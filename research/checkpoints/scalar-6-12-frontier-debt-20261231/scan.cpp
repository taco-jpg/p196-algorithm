#include <bits/stdc++.h>
using namespace std;
struct S{string p;int b;};
struct R{S s;int g;bool safe;};
R step(S const &s){int n=s.p.size();int q[1024],a[1025],b[1025],v[1024];int N=n+2,H=s.b>=10,B=18-s.b;for(int i=0;i<N;i++)q[i]=i<n?(unsigned char)s.p[i]:s.b;a[0]=0;b[N]=H;for(int i=0;i<N;i++)a[i+1]=(q[i]+a[i])/10;for(int i=N-1;i>=0;i--)b[i]=(q[i]+b[i+1])/10;int g=b[0];bool safe=s.b==12||g;for(int i=0;i<n;i++)safe|=q[i]>=10;string p(N,0);for(int i=0;i<N;i++){int lo=(q[i]+a[i])%10,hi=g?(i==0?1:(q[i-1]+b[i])%10):(q[i]+b[i+1])%10;p[i]=lo+hi;}while(!p.empty()&&(unsigned char)p.back()==B)p.pop_back();return {{move(p),B},g,safe};}
string key(S const&s){return char(s.b)+s.p;}
string show(S const&s){string z=to_string(s.b)+":";for(unsigned char x:s.p)z+=to_string(x)+",";return z;}
unordered_set<string> dead;long long num=0;int maxsteps=0;S longest;int LIM=18;
bool scan(S s){S init=s;vector<string> visited;unordered_map<string,int> path;int t=0,G=0;for(;t<2000;t++){if((int)s.p.size()>LIM)break;string k=key(s);if(dead.count(k))break;if(path.count(k)){cout<<"CYCLE "<<show(init)<<" t="<<t<<" first="<<path[k]<<" state="<<show(s)<<" G="<<G<<endl;return true;}path.emplace(k,t);visited.push_back(k);auto a=step(s);if(!a.safe)break;G+=a.g;s=move(a.s);}if(t>maxsteps){maxsteps=t;longest=init;cerr<<"new longest "<<t<<" "<<show(init)<<" G="<<G<<" final="<<show(s)<<" dead="<<dead.size()<<endl;}for(auto &x:visited)dead.insert(move(x));return false;}
int main(int argc,char**argv){int maxlen=argc>1?atoi(argv[1]):4;LIM=argc>2?atoi(argv[2]):18;for(int b:{6,12})for(int len=0;len<=maxlen;len++){string p(len,0);long long cnt=1;for(int i=0;i<len;i++)cnt*=19;for(long long j=0;j<cnt;j++){long long x=j;for(int i=0;i<len;i++)p[i]=x%19,x/=19;if(len&&(p[0]==0||p.back()==b))continue;if(scan({p,b}))return 0;num++;}cerr<<"DONE b="<<b<<" len="<<len<<" num="<<num<<" dead="<<dead.size()<<" max="<<maxsteps<<endl;}cout<<"NO CYCLE scanned="<<num<<" bound="<<LIM<<" max nonmemo steps="<<maxsteps<<endl;}

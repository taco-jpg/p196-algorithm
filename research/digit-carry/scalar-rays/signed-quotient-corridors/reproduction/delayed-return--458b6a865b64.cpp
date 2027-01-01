// Exact finite-state synthesis of U V^r W -> U V^(r+1) W under a chosen
// original growth calendar with 2*|V| growths. No bound on U or W lengths.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using V=vector<int>;
struct Edge{U s;int mask,x,y;};struct Node{U key;int par,x,origin=-1,tile=0;};
struct Solver{
 int p,D,cal,parity,cap,all,sh;int off[20];U smask;vector<Node>P,S;unordered_map<U,int>pi,si;
 long long pe=0,se=0,loops=0;bool over=false;bool found=false;
 bool G(int t){return (cal>>t)&1;}
 bool safe(int t,int q){return G(t)?q!=0&&q!=11:q>=10;}
 int port(U s,int t){return (s>>off[t])&(G(t)?63:3);}
 U state(U k){return k&smask;}int mask(U k){return (k>>sh)&all;}int que(U k){return k>>(sh+p);}
 U key(U s,int m,int q=0){return s|(U(m)<<sh)|(U(q)<<(sh+p));}
 template<class F>void walk(U s,int t,int q,U ns,int m,int x,int wanted,F&emit){
  if(t==p){if(q==wanted)emit(Edge{ns,m,x,q});return;}
  int a=port(s,t),l=a&1,h=(a>>1)&1,z=a>>2,g=G(t);int lr=q+l,ln=lr/10,dl=lr%10;
  if(safe(t,q))m|=1<<t;
  for(int hn=0;hn<2;hn++){int hr=q+hn;if(hr/10!=h)continue;int dh=hr%10;int y=dl+(g?z:dh);int b=ln+2*hn+4*(g?dh:0);walk(s,t+1,y,ns|(U(b)<<off[t]),m,x,wanted,emit);}
 }
 template<class F>void identity(U s,bool first,F emit){for(int x=first?1:0;x<19;x++)walk(s,0,x,0,0,x,x,emit);}
 bool term(U s,int m,int queue,int&outcenter){for(int c0=parity?0:-1;c0<=(parity?18:-1);c0+=2){int center=c0,mm=m;V tail;bool ok=true;for(int t=0;t<p;t++){
  V q=tail;if(center>=0)q.push_back(center);q.insert(q.end(),tail.rbegin(),tail.rend());int a=port(s,t),l=a&1,h=(a>>1)&1,z=a>>2;V d;for(int v:q){if(safe(t,v))mm|=1<<t;int x=v+l;d.push_back(x%10);l=x/10;}if(l!=h){ok=false;break;}if(G(t))d.push_back(z);int n=d.size();tail.clear();for(int j=0;j<n/2;j++)tail.push_back(d[j]+d[n-1-j]);center=n%2?2*d[n/2]:-1;
 }if(!ok||mm!=all||center!=c0||(int)tail.size()!=D)continue;for(int j=0;j<D;j++)if(tail[j]!=((queue>>(5*j))&31))ok=false;if(ok){outcenter=c0;return true;}}return false;}
 void addP(U k,int par,int x){if(pi.count(k))return;if((int)P.size()>=cap){over=true;return;}pi[k]=P.size();P.push_back({k,par,x});}
 void addS(U k,int par,int x,int origin,int tile){if(si.count(k))return;if((int)S.size()>=cap){over=true;return;}si[k]=S.size();S.push_back({k,par,x,origin,tile});}
 void looprec(U start,U s,int m,int origin,bool first,int depth,int tile){if(depth==D){if(s==start){loops++;addS(key(s,m,tile),-1,-1,origin,tile);}return;}identity(s,first,[&](const Edge&e){looprec(start,e.s,m|e.mask,origin,false,depth+1,tile|(e.x<<(5*depth)));});}
 void loop(U s,int m,int origin,bool first){looprec(s,s,m,origin,first,0,0);}
 void report(int idx,int center){V suffix,pre,tile;int cur=idx;while(S[cur].par!=-1){suffix.push_back(S[cur].x);cur=S[cur].par;}reverse(suffix.begin(),suffix.end());int origin=S[cur].origin,q=S[cur].tile;for(int j=0;j<D;j++)tile.push_back((q>>(5*j))&31);while(origin>=0){pre.push_back(P[origin].x);origin=P[origin].par;}reverse(pre.begin(),pre.end());cerr<<"WITNESS p="<<p<<" cal="<<cal<<" parity="<<parity<<" center="<<center<<"\n";for(auto [name,w]:vector<pair<string,V>>{{"U",pre},{"V",tile},{"W",suffix}}){cerr<<name<<":";for(int x:w)cerr<<x<<",";cerr<<"\n";}found=true;}
 bool run(int pp,int cc,int rr,int limit){p=pp;cal=cc;parity=rr;cap=limit;D=__builtin_popcount((unsigned)cal)/2;all=(1<<p)-1;sh=0;for(int t=0;t<p;t++){off[t]=sh;sh+=G(t)?6:2;}smask=(U(1)<<sh)-1;U root=0;for(int t=0;t<p;t++)if(G(t))root|=U(6)<<off[t];
 // Prefix equality; root is separately considered with a positive first symbol.
 loop(root,0,-1,true);identity(root,true,[&](Edge e){addP(key(e.s,e.mask),-1,e.x);});
 for(int i=0;i<(int)P.size()&&!over;i++){auto n=P[i];U s=state(n.key);int m=mask(n.key);loop(s,m,i,false);identity(s,false,[&](Edge e){pe++;addP(key(e.s,m|e.mask),i,e.x);});}
 if(!over)for(int i=0;i<(int)S.size()&&!over;i++){auto n=S[i];U s=state(n.key);int m=mask(n.key),q=que(n.key),center;if(term(s,m,q,center)){report(i,center);break;}int y=q&31;for(int x=0;x<19;x++){auto f=[&](Edge e){se++;int nq=(q>>5)|(x<<(5*(D-1)));addS(key(e.s,m|e.mask,nq),i,x,-1,0);};walk(s,0,x,0,0,x,y,f);}}
 cout<<p<<" "<<cal<<" "<<parity<<" "<<D<<" "<<P.size()<<" "<<S.size()<<" "<<loops<<" "<<pe<<" "<<se<<" "<<(found?"FOUND":over?"CAP":"COMPLETE_EMPTY")<<endl;return found;
 }
};
int main(int argc,char**argv){int lo=argc>1?atoi(argv[1]):2,hi=argc>2?atoi(argv[2]):5,cap=argc>3?atoi(argv[3]):100000;for(int p=lo;p<=hi;p++)for(int cal=0;cal<(1<<p);cal++){if(argc>4&&cal!=atoi(argv[4]))continue;int G=__builtin_popcount((unsigned)cal);if(G<2||G%2||G>8||2*p+4*G+p+5*(G/2)>63)continue;for(int r=0;r<2;r++){Solver s;if(s.run(p,cal,r,cap))return 0;}}}

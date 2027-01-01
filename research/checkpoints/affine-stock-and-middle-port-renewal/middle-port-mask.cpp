#include <bits/stdc++.h>
using namespace std;using V=vector<int>;using U=uint64_t;
// Exact finite quotient of full raw words P M C with a true center.
// M is represented by the set of coefficient categories it contains.
int cat(int q){return q==0?1:q<=8?2:q==9?4:q==11?8:16;}
struct Port{int l,h,d;};
struct Edge{int q,y,to;};
struct Rec{int end,out;};
struct Rel{vector<Port> p;vector<vector<Edge>> e;vector<array<vector<Rec>,32>> r;int g;
int id(int l,int h,int d)const{return g?(l*2+h)*10+d:l*2+h;}
Rel(int G):g(G){int D=g?10:1;for(int l=0;l<2;l++)for(int h=0;h<2;h++)for(int d=0;d<D;d++)p.push_back({l,h,d});int N=p.size();e.resize(N);r.resize(N);
for(int i=0;i<N;i++){auto s=p[i];for(int q=0;q<=18;q++)for(int b=0;b<2;b++)if((q+b)/10==s.h){int d=(q+b)%10,y=(q+s.l)%10+(g?s.d:d);e[i].push_back({cat(q),cat(y),id((q+s.l)/10,b,g?d:0)});}}
for(int start=0;start<N;start++){vector<char> seen(N*1024);V todo{start*1024};seen[todo[0]]=1;for(size_t j=0;j<todo.size();j++){int x=todo[j],s=x/1024,a=(x/32)%32,b=x%32;r[start][a].push_back({s,b});for(auto v:e[s]){int z=v.to*1024+(a|v.q)*32+(b|v.y);if(!seen[z]){seen[z]=1;todo.push_back(z);}}}}}
};
struct S{V p,c;int z,m;};
struct P{V out;int g,l,d;};
P prefix(const V&q,int u){int n=q.size();V h(n+1),r(n);h[n]=u;for(int i=n-1;i>=0;i--)h[i]=(q[i]+h[i+1])/10;int g=h[0],l=0,delay=1;for(int i=0;i<n;i++){int a=(q[i]+l)%10,b=(q[i]+h[i+1])%10;r[i]=a+(g?delay:b);l=(q[i]+l)/10;delay=b;}return {r,g,l,delay};}
struct C{V f,g;int fz,gz,high,extra;};
C center(const S&s,int l,int delay){V q=s.c;int M=q.size();if(s.z>=0)q.push_back(s.z);q.insert(q.end(),s.c.rbegin(),s.c.rend());int L=q.size();V d(L);int carry=l;for(int i=0;i<L;i++){int a=q[i]+carry;d[i]=a%10;carry=a/10;}C t;t.high=carry;t.fz=s.z<0?-1:2*d[M];for(int i=0;i<M;i++)t.f.push_back(d[i]+d[L-1-i]);if(s.z>=0){t.gz=-1;t.extra=d[0]+delay;for(int i=1;i<=M;i++)t.g.push_back(d[i]+d[L-i]);}else{t.gz=2*d[M];t.extra=-1;t.g.push_back(d[0]+delay);for(int i=1;i<M;i++)t.g.push_back(d[i]+d[L-i]);}return t;}
U encode(S const&s){U n=0;for(int x:s.p)n=19*n+x;for(int x:s.c)n=19*n+x;return (11*n+(s.z<0?0:1+s.z/2))*32+s.m;}
S decode(U x,int K,int M){S s;s.m=x%32;x/=32;int z=x%11;x/=11;s.z=z==0?-1:2*(z-1);s.c.resize(M);s.p.resize(K);for(int i=M-1;i>=0;i--){s.c[i]=x%19;x/=19;}for(int i=K-1;i>=0;i--){s.p[i]=x%19;x/=19;}return s;}
bool safe(S const&s){int m=s.m;if(s.z>=0)m|=cat(s.z);for(int q:s.p)m|=cat(q);for(int q:s.c)m|=cat(q);return (m&24)&&(m&22);}
// On the actual cut, high returned from the true suffix must agree with
// the middle terminal high. When G grows an odd input, the first emitted
// suffix cell enters the middle; retain its exact category.
template<class F> bool visit(S const&s,Rel const& rf,Rel const&rg,F f){for(int u=0;u<2;u++){auto p=prefix(s.p,u);auto&R=p.g?rg:rf;int start=R.id(p.l,u,p.g?p.d:0);for(auto rec:R.r[start][s.m]){auto port=R.p[rec.end];auto c=center(s,port.l,port.d);if(c.high!=port.h)continue;int m=rec.out;if(p.g&&c.extra>=0)m|=cat(c.extra);if(f(encode({p.out,p.g?c.g:c.f,p.g?c.gz:c.fz,m})))return true;}}return false;}

struct FastP{int g,st,idx;};struct FastC{int idx,extra;};
void test(int K,int M,Rel const&rf,Rel const&rg){int PN=1,CN=11;for(int i=0;i<K;i++)PN*=19;for(int i=0;i<M;i++)CN*=19;int Pstart=PN/19;int N=(PN-Pstart)*CN*32;vector<array<FastP,2>> pp(PN);array<vector<vector<FastC>>,2> cc;cc[0].resize(CN);cc[1].resize(CN);
for(int p=Pstart;p<PN;p++){V q(K);int x=p;for(int i=K-1;i>=0;i--){q[i]=x%19;x/=19;}for(int u=0;u<2;u++){auto a=prefix(q,u);int y=0;for(int z:a.out)y=y*19+z;auto&R=a.g?rg:rf;pp[p][u]={a.g,R.id(a.l,u,a.g?a.d:0),y-Pstart};}}
for(int c=0;c<CN;c++){S s=decode(c*32,0,M);for(int g=0;g<2;g++){auto&R=g?rg:rf;for(auto v:R.p){auto a=center(s,v.l,v.d);if(a.high!=v.h){cc[g][c].push_back({-1,0});continue;}int y=0;for(int z:(g?a.g:a.f))y=y*19+z;int z=g?a.gz:a.fz;cc[g][c].push_back({11*y+(z<0?0:1+z/2),g&&a.extra>=0?cat(a.extra):0});}}}
vector<unsigned char>lost(N);int left=N;for(int i=0;i<N;i++)if(!safe(decode((U)Pstart*CN*32+i,K,M))){lost[i]=1;left--;}
cout<<"K="<<K<<" M="<<M<<" total="<<N<<" initial_safe="<<left<<endl;int round=0;while(true){int changed=0;for(int i=0;i<N;i++)if(!lost[i]){int p=i/(CN*32)+Pstart,c=(i/32)%CN,m=i%32;bool fail=false;for(int u=0;u<2&&!fail;u++){auto a=pp[p][u];auto&R=a.g?rg:rf;int off=a.idx*CN*32;for(auto r:R.r[a.st][m]){auto b=cc[a.g][c][r.end];if(b.idx>=0&&lost[off+32*b.idx+(r.out|b.extra)]){fail=true;break;}}}if(fail){lost[i]=1;changed++;}}
left-=changed;cout<<"sweep="<<++round<<" lost="<<changed<<" left="<<left<<endl;if(!changed||!left)break;}if(left){for(int i=0;i<N;i++)if(!lost[i]){auto s=decode((U)Pstart*CN*32+i,K,M);cout<<"winning root: ";for(int a:s.p)cout<<a<<',';cout<<" mask="<<s.m<<" | ";for(int a:s.c)cout<<a<<',';cout<<" center="<<s.z<<'\n';break;}}}
int main(int argc,char**argv){Rel f(0),g(1);int K=argc>1?atoi(argv[1]):1,M=argc>2?atoi(argv[2]):1;test(K,M,f,g);}

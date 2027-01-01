#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using W=string;
struct Row{ W q; int c; }; // raw center coefficient, -1 even
struct Run{int l,r;unsigned char v;};
struct Edge{Row next; vector<int> f,d; bool safe;};
vector<Run> runs(const W&q){vector<Run> a;for(int i=0,j;i<(int)q.size();i=j){for(j=i+1;j<(int)q.size()&&q[j]==q[i];++j);a.push_back({i,j,(unsigned char)q[i]});}return a;}
bool neutral(int q){return q==0||q==9||q==18;}
W key(const Row&r){return r.q+char(r.c+1);}
vector<Run> stocks(const Row&r,int K){vector<Run>s;for(auto a:runs(r.q))if(neutral(a.v)&&a.r-a.l>=K)s.push_back(a);return s;}
Row step(const Row&r, bool &safe,vector<int>*car=nullptr,W*dig=nullptr){W a=r.q;if(r.c>=0)a+=char(r.c);a.append(r.q.rbegin(),r.q.rend());int L=a.size(),c=0;W D;vector<int>C{0};for(unsigned char q:a){int v=q+c;c=v/10;D+=char(v%10);C.push_back(c);}if(c)D+=char(c);assert(D.back());safe=false;int m=D.size()/2;W p;for(int i=0;i<m;i++){safe|=D[i]!=D[D.size()-1-i];p+=char(D[i]+D[D.size()-1-i]);}if(car)*car=move(C);if(dig)*dig=D;return{p,D.size()%2?2*D[m]:-1};}
Row expand(const Row&r,const vector<long long>&x,int K){W q;int j=0;for(auto a:runs(r.q)){long long n=a.r-a.l;if(neutral(a.v)&&n>=K){assert(n==K&&j<(int)x.size()&&x[j]>=0);n+=x[j++];}assert(n<1000000);q.append(n,char(a.v));}assert(j==(int)x.size());return{q,r.c};}
Row canon(Row r,int K){W q;for(auto a:runs(r.q))q.append(neutral(a.v)?min(K,a.r-a.l):a.r-a.l,char(a.v));return{q,r.c};}
Edge edge(const Row&r,int K){bool safe;vector<int>C;W D;Row y=step(r,safe,&C,&D);int L=C.size()-1,g=D.size()-L;auto S=stocks(r,K);auto R=runs(y.q);vector<int> m(R.size()),f;for(auto a:S){assert(a.r-a.l==K);int i=a.l+2,j=L+g-i;int v=a.v;assert(i<(int)r.q.size()&&j>i&&j<L);assert(r.q[i]==v&&r.q[i-1]==v);assert((v+C[i])/10==C[i]&&(v+C[j])/10==C[j]);if(g)assert(r.q[i-1]==v);int out=2*v-9*(C[i]+C[j]);assert(neutral(out));assert(y.q[i]==out);int t=0;while(R[t].r<=i)++t;assert(R[t].v==out);m[t]=1;f.push_back(t);}
W q;vector<int>d,ind(R.size(),-1);for(int t=0;t<(int)R.size();++t){auto a=R[t];int n=a.r-a.l;if(neutral(a.v)&&(m[t]||n>=K)){ind[t]=d.size();d.push_back(n-K);n=K;}q.append(n,char(a.v));}for(int &j:f){j=ind[j];assert(j>=0);}return{{q,y.c},f,d,safe};}
vector<long long> applyedge(const Edge&e,const vector<long long>&x){vector<long long>y(e.d.begin(),e.d.end());assert(x.size()==e.f.size());for(int i=0;i<(int)x.size();++i)y[e.f[i]]+=x[i];return y;}
// A closed macro maps each input stock to one output stock. Solve x<=Mx+d.
// For a transient node maximal feasible x equals d+sum(max predecessors).
// For a cycle node require nonnegative sum of effective d around its cycle.
bool solve(const vector<int>&f,const vector<long long>&d, vector<long long>&x){int n=f.size();assert(d.size()==f.size());vector<int>in(n);vector<long long>a=d;x.assign(n,0);for(int j:f){assert(j>=0&&j<n);in[j]++;}vector<int>Q;for(int i=0;i<n;i++)if(!in[i])Q.push_back(i);for(size_t k=0;k<Q.size();k++){int i=Q[k];if(a[i]<0)return false;x[i]=a[i];int j=f[i];a[j]+=a[i];if(!--in[j])Q.push_back(j);}for(int i=0;i<n;i++)if(in[i]){vector<int>cyc;int j=i;long long sum=0;do{cyc.push_back(j);in[j]=0;sum+=a[j];j=f[j];}while(j!=i);if(sum<0)return false;long long z=0,lo=0;for(size_t k=1;k<cyc.size();k++){z+=a[cyc[k]];lo=min(lo,z);}x[i]=-lo;for(size_t k=1;k<cyc.size();k++)x[cyc[k]]=x[cyc[k-1]]+a[cyc[k]];}for(int i=0;i<n;i++)assert(x[i]>=0);vector<long long>y=d;for(int i=0;i<n;i++)y[f[i]]+=x[i];for(int i=0;i<n;i++)assert(y[i]>=x[i]);return true;}
void printrow(const Row&r){for(unsigned char q:r.q)cout<<char('A'+q);cout<<" center "<<r.c<<'\n';}
W a3(){int a[]={1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2};W x;for(int v:a)x+=char(v);return x;}
W comp(W x){for(char &v:x)v=18-v;return x;}
W rev(W x){reverse(x.begin(),x.end());return x;}
Row p53(mt19937_64&rng,int K,int n){W A=a3(),B=rev(comp(A)),C=comp(A),D=rev(A);auto stk=[&](int v){return W(1+rng()%(K+4),char(v));};W q=A+stk(9)+B+stk(18);for(int j=0;j<n;j++)q+=C+stk(9)+D+stk(0)+A+stk(9)+B+stk(18);return canon({q,18},K);}
Row randrow(mt19937_64&rng,int K,int width,int n){W q;int left=1+rng()%width;for(int i=0;i<left;i++)q+=char(i? rng()%19:1+rng()%18);for(int j=0;j<n;j++){q+=W(K,char(9*(rng()%3)));int v=rng()%width;for(int k=0;k<v;k++)q+=char(rng()%19);}return canon({q,rng()%2?-1:int(2*(rng()%10))},K);}
struct Node{Row r;Edge e;};
int main(int argc,char**argv){int K=argc>1?atoi(argv[1]):5,mode=argc>2?atoi(argv[2]):0,N=argc>3?atoi(argv[3]):10000,T=argc>4?atoi(argv[4]):300;assert(K>=4);mt19937_64 rng(196+K*99+mode);long long edges=0,ctrl=0,returns=0,feasible=0,good=0,ended=0,cap=0;int best=0,maxstocks=0;for(int k=0;k<N;k++){Row r=mode==0?randrow(rng,K,1+k%8,1+k%8):p53(rng,K,1+k%4);unordered_map<W,int>seen;vector<Node>h;for(int t=0;t<T;t++){if(r.q.size()>1000){cap++;break;}auto it=seen.find(key(r));if(it!=seen.end()){
 int a=it->second,b=h.size(),n=stocks(r,K).size();returns++;vector<int>f(n);for(int i=0;i<n;i++)f[i]=i;vector<long long>d(n);for(int j=a;j<b;j++){auto&e=h[j].e;d=applyedge(e,d);for(int&i:f)i=e.f[i];}vector<long long>x;if(solve(f,d,x)){feasible++;
 vector<int>cyc(n,1),in(n);for(int j:f)in[j]++;vector<int>queue;for(int i=0;i<n;i++)if(!in[i])queue.push_back(i);for(size_t i=0;i<queue.size();i++){int z=queue[i];cyc[z]=0;if(!--in[f[z]])queue.push_back(f[z]);}
 auto xx=x;vector<long long>sl(cyc.begin(),cyc.end());bool ok=true;long long M=0;for(int j=a;j<b;j++){auto&e=h[j].e;xx=applyedge(e,xx);vector<long long>ns(e.d.size());for(int i=0;i<(int)sl.size();i++)ns[e.f[i]]+=sl[i];sl=move(ns);for(int i=0;i<(int)xx.size();i++)if(xx[i]<0){if(!sl[i])ok=false;else M=max(M,(-xx[i]+sl[i]-1)/sl[i]);}}for(int i=0;i<n;i++)x[i]+=M*cyc[i];
 if(ok){good++;cout<<"CANDIDATE "<<a<<' '<<b<<" stocks "<<n<<" seed ";printrow(r);cout<<"x ";for(auto v:x)cout<<v<<',';cout<<"\n";return 0;}
 }break;
 }seen[key(r)]=h.size();auto e=edge(r,K);if(!e.safe){ended++;break;}edges++;maxstocks=max(maxstocks,(int)e.f.size());if((edges%13)==0){vector<long long>x(e.f.size(),3);auto y=applyedge(e,x);bool safe;auto s=step(expand(r,x,K),safe);auto w=expand(e.next,y,K);assert(safe&&s.q==w.q&&s.c==w.c);ctrl++;}h.push_back({r,e});r=move(e.next);best=max(best,t+1);}
 if((k+1)%1000==0||k+1==N)cout<<"trials="<<k+1<<" edges="<<edges<<" controls="<<ctrl<<" returns="<<returns<<" macroFeasible="<<feasible<<" genuine="<<good<<" ended="<<ended<<" cap="<<cap<<" maxHistory="<<best<<" maxStocks="<<maxstocks<<endl;
 } return 0; }

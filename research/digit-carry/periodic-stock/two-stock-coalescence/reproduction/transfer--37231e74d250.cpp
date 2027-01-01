#include <bits/stdc++.h>
using namespace std;
using S=string;
const int K=6;
int p,r, maxT=200; bool primitiveOnly=true; int coupling=0;
mt19937_64 rng(202612311959ULL);
struct State{S h,a,j,b,z;int c=-1; bool operator==(const State&x)const{return tie(h,a,j,b,z,c)==tie(x.h,x.a,x.j,x.b,x.z,x.c);}};
S rep(S w,int k){S s;while(k--)s+=w;return s;}
S rev(S s){reverse(s.begin(),s.end());return s;}
S expand(const State&s,int x=0,int y=0){assert(K+x>=0&&K+y>=0);S u=s.h+rep(s.a,K+x)+s.j+rep(s.b,K+y)+s.z;return u+(s.c>=0?S(1,char(s.c)):S())+rev(u);}
S norm(const S&q,vector<int>*carry=nullptr){S d;int c=0;if(carry)carry->push_back(c);for(int x:q){int v=x+c;d+=char(v%10);c=v/10;if(carry)carry->push_back(c);}if(c)d+=char(c);return d;}
S fold(const S&d){S y;for(int i=0;i<(int)d.size();i++)y+=char(d[i]+d[d.size()-1-i]);return y;}
S nextq(const S&q){return fold(norm(q));}
bool primitive(const S&s){for(int d=1;d<(int)s.size();d++)if(s.size()%d==0&&rep(s.substr(0,d),s.size()/d)==s)return false;return true;}
// Each exact splice certificate returns a periodic interval in the next half-row.
struct Run{int l,r,i;S v;};
bool transport(const S&q,const S&d,const S&y,const vector<int>&c,int i,int a,Run&out){int n=q.size(),g=d.size()-q.size(),j=n+g-i,m=y.size()/2;
 if(i<=0||i+a>m||j+a>n||i+a>=j)return false;
 S w=q.substr(i,a),v=rev(w),u=q.substr(j,a);
 if(g){S ch=q.substr(n-i,1);if(v+ch!=ch+u)return false;}else if(v!=u)return false;
 if(c[i]!=c[i+a]||c[j]!=c[j+a])return false;
 S tile(a,0);for(int k=0;k<a;k++)tile[k]=d[i+k]+d[j+a-1-k];
 if(y.substr(i,a)!=tile||(primitiveOnly&&!primitive(tile)))return false;
 int l=i,rr=i+a;while(l>1&&y[l-1]==y[l-1+a])l--;while(rr<m&&y[rr]==y[rr-a])rr++;
 out={l,rr,i,tile};return true;
}
struct Result{State s;int da,db,g;};
// Return only certified, independently pumpable transitions. Canonical cut at maximal interval endpoints.
bool step(const State&s,Result&out){if(s.h.empty()||s.h[0]==0||s.a.size()!=p||s.b.size()!=r)return false;
 S q=expand(s);vector<int>c;S d=norm(q,&c);if(d==rev(d))return false;S y=fold(d);int m=y.size()/2;
 int i=s.h.size()+(K/2)*p,k=s.h.size()+K*p+s.j.size()+(K/2)*r;
 Run A,B;if(!transport(q,d,y,c,i,p,A)||!transport(q,d,y,c,k,r,B))return false;
 if(A.r>B.l){int lo=max(B.l,A.i+p),hi=min(A.r,B.i);if(lo>hi)return false;int cut=(lo+hi)/2;A.r=cut;B.l=cut;}
 if(A.r-A.l<p||B.r-B.l<r||A.r>B.l||A.l<1||B.r>m)return false;
 int na=(A.r-A.l)/p,nb=(B.r-B.l)/r;int e=A.l+na*p,f=B.l+nb*r;
 State t{y.substr(0,A.l),y.substr(A.l,p),y.substr(e,B.l-e),y.substr(B.l,r),y.substr(f,m-f),y.size()%2?int(y[m]):-1};
 if(t.h.empty()||t.h[0]==0)return false;
 out={t,na-K,nb-K,int(d.size()-q.size())};
 if(expand(t,na-K,nb-K)!=y){cerr<<"bad reconstruction\n";abort();}
 return true;}
void print(const State&s,ostream&o){for(auto x:{s.h,s.a,s.j,s.b,s.z}){o<<" [";for(int v:x)o<<v<<",";o<<"]";}o<<" c="<<s.c;}
S randomw(int n,bool head=false){S s(n,0);for(char&c:s)c=rng()%19;if(head)s[0]=1+rng()%18;return s;}
struct Center{S w,z;int c;};
vector<Center> centers;
// centered periodic word: m is full body residue modulo 2r. Fold m/2 entries after K blocks.
void loadcenters(){int q,N;cin>>q>>N;assert(q==r);for(int i=0;i<N;i++){int m,h,e;cin>>m;S w(r,0);for(char&x:w){int a;cin>>a;x=a;}cin>>h>>e;for(int j=0;j<6*e;j++){int dummy;cin>>dummy;}if(!primitiveOnly||primitive(w))centers.push_back({w,w.substr(0,m/2),m%2?int(w[(m/2)%r]):-1});}sort(centers.begin(),centers.end(),[](auto&a,auto&b){return tie(a.w,a.z,a.c)<tie(b.w,b.z,b.c);});centers.erase(unique(centers.begin(),centers.end(),[](auto&a,auto&b){return tie(a.w,a.z,a.c)==tie(b.w,b.z,b.c);}),centers.end());}
bool mergeable(const State&s){int d=gcd(p,r);S w=s.a+s.j+s.b;for(int i=d;i<(int)w.size();i++)if(w[i]!=w[i-d])return false;return true;}
uint64_t edges=0,controls=0,trials=0,cycles=0,debtCycles=0,merges=0;int deepest=0,maxgain=0;bool hit=false;int budget=4;
struct Score{int merit,depth,da,db,ma,mb;};
Score probe(State s){trials++;vector<State> hist;vector<pair<int,int>> deb;int a=0,b=0,ma=0,mb=0,best=0;
 for(int t=0;t<maxT;t++){
 if(s.h.size()+s.j.size()+s.z.size()>240||min(a,b)<-budget)break;
 auto it=find(hist.begin(),hist.end(),s);if(it!=hist.end()){int k=it-hist.begin();int da=a-deb[k].first,db=b-deb[k].second;cycles++;cout<<"cycle T="<<t-k<<" gains="<<da<<","<<db<<"\n";bool merged=any_of(hist.begin()+k,hist.end(),mergeable);if(merged)merges++;if((da>=0&&db>=0&&da+db>0)||(merged&&p*da+r*db>0)){hit=true;cout<<"transferable="<<merged<<"\n";for(int j=k;j<t;j++){print(hist[j],cout);cout<<" cumulative "<<deb[j].first<<","<<deb[j].second<<"\n";}cout.flush();}else debtCycles++;break;}
 hist.push_back(s);deb.push_back({a,b});Result R;if(!step(s,R))break;edges++;
 if(edges%53==0){for(int x:{0,1,3})for(int y:{0,2,4}){if(x+R.da<-K||y+R.db<-K)continue;S lhs=nextq(expand(s,x,y)),rhs=expand(R.s,x+R.da,y+R.db);assert(lhs==rhs);controls++;}}
 a+=R.da;b+=R.db;ma=min(ma,a);mb=min(mb,b);s=move(R.s);best=max(best, t+1+4*(min(a,0)+min(b,0))+2*(ma+mb));maxgain=max(maxgain,min(a,b));
 }
 int depth=hist.size();if(depth>deepest){deepest=depth;cout<<"new depth "<<depth<<" gains "<<a<<","<<b<<" min "<<ma<<","<<mb<<" start";print(hist[0],cout);cout<<"\n";}
 return {best,depth,a,b,ma,mb};}
void couple(State& s){if(!coupling)return;s.a=s.b;if(coupling==1||coupling==3)for(char&x:s.a)x=18-x;if(coupling>=3)reverse(s.a.begin(),s.a.end());int rot=rng()%p;rotate(s.a.begin(),s.a.begin()+rot,s.a.end());}
State fresh(int h,int j){State s;auto& c=centers[rng()%centers.size()];s.h=randomw(h,true);do{s.a=randomw(p);}while(primitiveOnly&&!primitive(s.a));s.j=randomw(j);s.b=c.w;s.z=c.z;s.c=c.c;couple(s);return s;}
int main(int argc,char**argv){p=atoi(argv[1]);r=atoi(argv[2]);int samples=atoi(argv[3]);budget=atoi(argv[4]);primitiveOnly=atoi(argv[5]);if(argc>6)coupling=atoi(argv[6]);if(coupling)assert(p==r);loadcenters();if(centers.empty())return 1;cout<<"p="<<p<<" r="<<r<<" center types="<<centers.size()<<" primitive="<<primitiveOnly<<" budget="<<budget<<"\n";
 for(auto [h,j]:vector<pair<int,int>>{{1,0},{1,2},{2,4},{4,1},{4,4},{8,8},{16,4},{4,16},{16,16}}){vector<pair<int,State>>pool;for(int it=0;it<samples&&!hit;it++){State s;if(pool.empty()||rng()%3==0)s=fresh(h,j);else{s=pool[rng()%pool.size()].second;for(int e=1+rng()%4;e;e--){int k=rng()%5;if(k==0)s.h[rng()%h]=rng()%19,s.h[0]=max(char(1),s.h[0]);else if(k==1&&j)s.j[rng()%j]=rng()%19;else if(k==2)s.a[rng()%p]=rng()%19;else if(k==3){auto& c=centers[rng()%centers.size()];s.b=c.w;s.z=c.z;s.c=c.c;}else rotate(s.a.begin(),s.a.begin()+1,s.a.end());}}
 if(coupling){couple(s);}if(primitiveOnly&&!primitive(s.a))continue;auto sc=probe(s);if(pool.size()<64||sc.merit>pool.back().first){if(none_of(pool.begin(),pool.end(),[&](auto&x){return x.second==s;})){pool.push_back({sc.merit,s});stable_sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.first>b.first;});if(pool.size()>64)pool.pop_back();}}}
 cout<<"h="<<h<<" j="<<j<<" trials="<<trials<<" edges="<<edges<<" controls="<<controls<<" deepest="<<deepest<<" maxgain="<<maxgain<<" cycles="<<cycles<<" debtCycles="<<debtCycles<<" mergeCycles="<<merges<<"\n"<<flush;if(hit)return 0;}
 return 0;
}

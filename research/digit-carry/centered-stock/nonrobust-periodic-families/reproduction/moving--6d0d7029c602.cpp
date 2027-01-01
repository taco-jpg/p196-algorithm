#define main fixed_main
#include "scout.cpp"
#undef main
struct MState{string cap,w;int m;bool operator==(const MState&b)const{return cap==b.cap&&w==b.w&&m==b.m;}};
int M(int m){return 8*p+m;}
string expand(const MState&s,int extra=0){string a=s.cap;for(int i=0;i<M(s.m)+2*p*extra;i++)a+=s.w[i%p];a+=string(s.cap.rbegin(),s.cap.rend());return a;}
string normalize(const string&q){string d;int c=0;for(unsigned char x:q){int v=x+c;d+=char(v%10);c=v/10;}if(c)d+=char(c);return d;}
string nextq(const string&q){string d=normalize(q);int n=d.size();string y(n,0);for(int i=0;i<n;i++)y[i]=d[i]+d[n-1-i];return y;}
bool safe(const string&q){bool hi=false,other=false;for(unsigned char x:q)hi|=x>=10,other|=x!=0&&x!=11;return hi&&other;}
bool canon(const string&q,MState& s){int n=q.size(),k=1;for(int i=0;i<n-p;i++)if(q[i]!=q[i+p])k=max(k,1+min(i,n-p-1-i));if(n-2*k<4*p)return false;s.cap=q.substr(0,k);s.w=q.substr(k,p);s.m=(n-2*k)%(2*p);return true;}
bool primitive(const string&w){for(int d=1;d<p;d++)if(p%d==0){bool eq=true;for(int i=d;i<p;i++)eq&=w[i]==w[i%d];if(eq)return false;}return true;}
bool primitive_only=false;
bool stepm(MState& s,int& delta){string q=expand(s);if(!safe(q))return false;string y=nextq(q);MState r;if(!canon(y,r)||(primitive_only&&!primitive(r.w)))return false;int d=int(y.size())-int(expand(r).size());assert(d%(2*p)==0);delta=d/(2*p);s=move(r);return true;}
void printm(const MState&s){cout<<" m "<<s.m<<" w";for(int v:s.w)cout<<" "<<v;cout<<" cap";for(int v:s.cap)cout<<" "<<v;cout<<endl;}
int maxcap; uint64_t control=0;int maxdef=0,netbest=0,lim=2;
int probem(MState s){trials++;int net=0;vector<MState> hist;vector<int> gains;hist.reserve(64);for(int t=0;t<500;t++){if(s.cap.size()>300)break;auto i=find(hist.begin(),hist.end(),s);if(i!=hist.end()){int k=i-hist.begin();int gain=accumulate(gains.begin()+k,gains.end(),0);cout<<"CYCLE "<<t-k<<" net="<<gain<<endl;for(;i!=hist.end();i++)printm(*i);hit=true;return t;}hist.push_back(s);maxcap=max(maxcap,int(s.cap.size()));int delta;if(!stepm(s,delta))break;gains.push_back(delta);net+=delta;maxdef=max(maxdef,-net);netbest=max(netbest,net);edges++;if((edges%101)==0){for(int j=2;j<=4;j++){string a=nextq(expand(hist.back(),j));if(j+delta>=0)assert(a==expand(s,j+delta));control++;}}if(net < -lim)break;}int t=hist.size();best=max(best,t);return t;}
MState fresh(int n){int id;do{id=rng()%N.size();}while(primitive_only&&!primitive(N[id].w));auto &z=N[id];MState s{string(n,0),z.w,z.m};s.cap[0]=z.q;for(int j=1;j<n;j++)s.cap[j]=rng()%19;return s;}
int main(int argc,char**argv){load();int samples=atoi(argv[1]);if(argc>2)lim=atoi(argv[2]);if(argc>3)primitive_only=atoi(argv[3]);for(int a:{1,3,5,10,20,40,60}){trials=edges=best=maxcap=control=maxdef=netbest=0;vector<pair<int,MState>>pool;for(int k=0;k<samples;k++){MState s;if(pool.empty()||rng()%4==0)s=fresh(a);else{s=pool[rng()%pool.size()].second;int edits=1+rng()%min(5,a);while(edits--){int j=rng()%a;if(j==0){if(rng()%2)s=fresh(a);else s.cap[0]=1+rng()%18;}else s.cap[j]=rng()%19;}}int score=probem(s);if(hit)return 0;if(pool.size()<64||score>=pool.back().first){bool dup=false;for(auto&x:pool)if(x.second==s)dup=true;if(!dup){pool.push_back({score,s});stable_sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.first>b.first;});if(pool.size()>64)pool.pop_back();}}}cout<<"p="<<p<<" cap="<<a<<" starts="<<trials<<" edges="<<edges<<" max="<<best<<" maxcap="<<maxcap<<" maxdef="<<maxdef<<" netbest="<<netbest<<" controls="<<control<<endl;}}

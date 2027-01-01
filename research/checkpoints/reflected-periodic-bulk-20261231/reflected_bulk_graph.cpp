// Exact spatial transfer graph for temporally periodic folded sums.
// Digits are encoded 0..18, each carry is an actual decimal carry 0 or 1.
// No reliance on a fixed finite orbit length. Searches periodic caps with reflected bulk.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using W=vector<int>;
struct Ring{W w;vector<W> a,b,x,y;unsigned safe;int j;};
struct Node{U key;uint32_t parent;U word;};
int T,G; unsigned cal,fullmask;int gi[20],PB;vector<Node> nodes;unordered_map<U,uint32_t> seen;
string digits(W w){string s;for(int i:w)s+=char(48+i);return s;}
string bits(unsigned a){string s;for(int t=0;t<T;t++)s+=char('0'+((a>>t)&1));return s;}
unsigned rotcal(unsigned a,int t){return ((a>>t)|(a<<(T-t)))&fullmask;}
void calendars(int t,int s,int s0,unsigned g,set<unsigned>&C){if(t==T){if(s==s0&&g){for(int i=1;i<T;i++)g=min(g,rotcal(g,i)); // use correct canonicalization below at caller
C.insert(g);}return;}for(int b=0;b<2;b++){int gr=(s+b)/10,x=s%10,y=(s+b)%10,n=gr?1+x:x+y;if(n)calendars(t+1,n,s0,g|(gr<<t),C);}}
// canonical rotation; normalization after generation also corrects duplicate forms.
unsigned canon(unsigned g){unsigned m=g;for(int i=1;i<T;i++)m=min(m,rotcal(g,i));return m;}
bool ringtrace(W w,Ring &r){r.w=w;r.safe=0;r.a.clear();r.b.clear();r.x.clear();r.y.clear();int p=w.size();W v=w;for(int t=0;t<T;t++){int j=0;while(j<p&&v[j]==9)j++;if(j==p)return false;int c=v[j]>9;W a(p),b(p),x(p),y(p),z(p);for(int k=1;k<=p;k++){int i=(j+k)%p;a[i]=c;c=(v[i]+c)/10;x[i]=(v[i]+a[i])%10;}c=v[j]>9;for(int k=1;k<=p;k++){int i=(j-k+p)%p;b[i]=c;c=(v[i]+b[i])/10;y[i]=(v[i]+b[i])%10;}int g=(cal>>t)&1;for(int i=0;i<p;i++){int yy=y[(i-g+p)%p];z[i]=x[i]+yy;if(x[i]!=yy)r.safe|=1u<<t;}r.a.push_back(a);r.b.push_back(b);r.x.push_back(x);r.y.push_back(y);v=z;}return v==w;}
U port(const Ring&r,int j){int p=r.w.size();U k=0;for(int t=0;t<T;t++){k|=U(r.a[t][j])<<t;k|=U(r.b[t][(j-1+p)%p])<<(T+t);if(gi[t]>=0)k|=U(r.y[t][(j-1+p)%p])<<(2*T+4*gi[t]);}return k;}
map<U,vector<Ring>> goals;set<W> ring_seen;
void ringenum(W &w,int r){int p=w.size(),i=0;while(i<p&&w[i]>=0)i++;if(i<p){int j=(r-i+p)%p;for(int x=0;x<19;x++){w[i]=w[j]=x;ringenum(w,r);}w[i]=w[j]=-1;return;}W m=w;for(int k=1;k<p;k++){W z=w;rotate(z.begin(),z.begin()+k,z.end());if(z==w)return;m=min(m,z);}if(!ring_seen.insert(m).second)return;
// Check at least one physical initial center: even length, or even-valued odd center.
bool center=false;for(int rr=0;rr<p;rr++){bool ok=1;for(int i=0;i<p;i++)if(m[i]!=m[(rr-i+p)%p])ok=0;if(!ok)continue;if(p%2||rr%2){center=true;break;}for(int i=0;i<p;i++)if((2*i)%p==rr&&m[i]%2==0)center=true;}if(!center)return;
Ring R;if(!ringtrace(m,R))return;for(int j=0;j<p;j++){R.j=j;goals[port(R,j)].push_back(R);}}
void makegoals(){goals.clear();ring_seen.clear();for(int p=1;p<=G;p++)if(G%p==0){for(int r=0;r<min(p,2);r++){W w(p,-1);ringenum(w,r);}}}
uint32_t paridx;U inport;unsigned capsafe;bool outer;size_t limit;bool found=false;Ring winner;uint32_t wi;
void insert(U out,U word,unsigned safe){U key=out|(U(safe|capsafe)<<PB);if(seen.count(key))return;uint32_t i=nodes.size();seen[key]=i;nodes.push_back({key,paridx,word});auto it=goals.find(out);if(it!=goals.end()){for(auto &r:it->second)if((safe|capsafe|r.safe)==fullmask){found=true;winner=r;wi=i;return;}}}
void rec(int t,int s,int s0,U out,U word,unsigned safe){if(found||nodes.size()>=limit)return;if(t==T){if(s==s0)insert(out,word,safe);return;}if(s<0||s>18||(outer&&s==0))return;int a=(inport>>t)&1,bo=(inport>>(T+t))&1;int ao=(s+a)/10,x=(s+a)%10;U oo=out|(U(ao)<<t);for(int b=0;b<2;b++){if((s+b)/10!=bo)continue;int y=(s+b)%10;int yy=gi[t]>=0?(inport>>(2*T+4*gi[t]))&15:y;int ns=x+yy;U next=oo|(U(b)<<(T+t));if(gi[t]>=0)next|=U(y)<<(2*T+4*gi[t]);rec(t+1,ns,s0,next,word|(U(s)<<(5*t)),safe|(unsigned(x!=yy)<<t));}}
void expand(U k,bool first){inport=k&((U(1)<<PB)-1);capsafe=k>>PB;outer=first;for(int s=first?1:0;s<=18;s++)rec(0,s,s,0,0,0);}
void search(int maxT,size_t maxnodes){for(T=2;T<=maxT;T++){fullmask=(1u<<T)-1;set<unsigned>C,C2;for(int s=1;s<=18;s++)calendars(0,s,s,0,C);for(unsigned g:C)C2.insert(canon(g));for(unsigned g:C2){cal=g;G=__builtin_popcount(cal);PB=2*T+4*G;if(PB+T>64||5*T>64)continue;int q=0;for(int t=0;t<T;t++)gi[t]=((g>>t)&1)?q++:-1;makegoals();if(goals.empty()){cout<<T<<" "<<bits(g)<<" NO_RINGS\n";continue;}unsigned best=0;for(auto&[p,rs]:goals)for(auto&r:rs)best=max(best,(unsigned)__builtin_popcount(r.safe));cout<<T<<" "<<bits(g)<<" goals="<<goals.size()<<" intrinsic="<<best<<flush;
U start=U(g)<<T;for(int i=0;i<G;i++)start|=U(1)<<(2*T+4*i);nodes.clear();seen.clear();limit=maxnodes;found=false;paridx=UINT32_MAX;expand(start,true);size_t at=0;while(at<nodes.size()&&!found&&nodes.size()<limit){paridx=at;expand(nodes[at].key,false);at++;}cout<<" nodes="<<nodes.size()<<" expanded="<<at<<(found?" FOUND":at==nodes.size()?" EXHAUSTED":" LIMIT")<<endl;if(found){vector<U> cols;uint32_t i=wi;while(i!=UINT32_MAX){cols.push_back(nodes[i].word);i=nodes[i].parent;}reverse(cols.begin(),cols.end());cout<<"calendar "<<bits(g)<<" ring "<<digits(winner.w)<<" cut "<<winner.j<<" safe "<<bits(winner.safe)<<"\n";for(int t=0;t<T;t++){cout<<"row "<<t<<" ";for(U col:cols)cout<<char(48+((col>>(5*t))&31));cout<<"\n";}return;}}}}
int main(int argc,char**argv){search(argc>1?atoi(argv[1]):12,argc>2?stoull(argv[2]):2000000);}

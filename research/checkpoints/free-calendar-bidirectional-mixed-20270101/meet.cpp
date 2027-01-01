#include <bits/stdc++.h>
using namespace std;
struct Edge{int y,b;};struct Node{string p;int parent;string x;};struct Side{vector<Node> n;unordered_map<string,int> id;vector<int> front;bool closed=false;};
int port(int l,int h,int d){return l+2*h+4*d;}
vector<int> gp;int T;long long visits=0;bool halt=false;
using Local=array<vector<Edge>,19>;
Local local(int a,int g,bool in,bool first){int l=a%2,h=a/2%2,d=a/4;Local o;for(int x=first?1:0;x<19;x++){
 if(in){for(int v=0;v<2;v++){int B=x+v-10*h;if(B<0||B>9)continue;int u=(x+l)/10,A=(x+l)%10;o[x].push_back({A+(g?d:B),port(u,v,g?B:0)});}}
 else{int B=(x+h)%10,H=(x+h)/10;if(g&&B!=d)continue;for(int L=0;L<2;L++){if((x+L)/10!=l)continue;int A=(x+L)%10;for(int D=0;D<(g?10:1);D++)o[x].push_back({A+(g?D:B),port(L,H,D)});}}
 }return o;}
template<class Emit> void expand(const string &p,bool in,bool first,Emit emit){vector<Local> a;for(int t=0;t<T;t++)a.push_back(local((unsigned char)p[t],gp[t]/2,in,first));int start=0;auto size=[&](int t){int n=0;for(auto&v:a[t])n+=v.size();return n;};for(int t=1;t<T;t++)if(size(t)<size(start))start=t;string b(T,0),x(T,0);vector<unsigned> reach(T+1);
 for(int r=0;r<19&&!halt;r++){reach[T]=1u<<r;for(int j=T-1;j>=0;j--){int t=(start+j)%T;unsigned m=0;for(int q=0;q<19;q++)for(auto e:a[t][q])if(reach[j+1]>>e.y&1u){m|=1u<<q;break;}reach[j]=m;}if(!(reach[0]>>r&1u))continue;
 auto rec=[&](auto&&self,int j,int q)->void{if(halt)return;if(j==T){++visits;emit(b,x);return;}int t=(start+j)%T;x[t]=q;for(auto e:a[t][q])if(reach[j+1]>>e.y&1u){b[t]=e.b;self(self,j+1,e.y);if(halt)return;}};rec(rec,0,r);}}
int main(int argc,char**argv){int limit=argc>1?atoi(argv[1]):100000,depth=argc>2?atoi(argv[2]):30,maxcal=argc>3?atoi(argv[3]):1000;int count=0,meetN=0,closedN=0,truncN=0;long long total=0;
 while(count<maxcal&&cin>>T){gp.resize(T);for(int&i:gp)cin>>i;count++;Side A,B;string a,b;for(int z:gp){int g=z/2,p=z%2;a+=char(port(0,g,g));b+=char(port(p,1-p,g?9*p:0));}A.n.push_back({a,-1,{}});A.front={0};B.n.push_back({b,-1,{}});B.id[b]=0;B.front={0};bool found=false,cut=false;int ma=-1,mb=-1,da=0,db=0;visits=0;
 for(int d=0;d<depth;d++){bool in=da==0||A.front.size()<=B.front.size();Side &s=in?A:B,&other=in?B:A;bool first=in&&da==0;vector<int> next;halt=false;for(int i:s.front){string p=s.n[i].p;expand(p,in,first,[&](const string& q,const string& x){if(s.id.count(q))return;if((int)s.n.size()>=limit){halt=true;cut=true;return;}int j=s.n.size();s.id[q]=j;s.n.push_back({q,i,x});next.push_back(j);auto it=other.id.find(q);if(it!=other.id.end()){found=true;ma=in?j:it->second;mb=in?it->second:j;halt=true;}});if(halt)break;}if(in)da++;else db++;s.front=move(next);if(!halt&&s.front.empty())s.closed=true;if(found||cut||A.closed||B.closed)break;}
 total+=visits;cout<<"calendar "<<count<<" T "<<T<<" depths "<<da<<","<<db<<" vertices "<<A.n.size()<<","<<B.n.size()<<" paths "<<visits<<" status "<<(found?"MEET":cut?"LIMIT":A.closed||B.closed?"CLOSED":"DEPTH")<<"\n";
 if(found){meetN++;vector<string>X,Y;for(int i=ma;A.n[i].parent>=0;i=A.n[i].parent)X.push_back(A.n[i].x);reverse(X.begin(),X.end());for(int i=mb;B.n[i].parent>=0;i=B.n[i].parent)Y.push_back(B.n[i].x);X.insert(X.end(),Y.begin(),Y.end());cout<<"HEAD";for(int t=0;t<T;t++){cout<<" |";for(auto&c:X)cout<<" "<<(int)(unsigned char)c[t];}cout<<"\n";}else if(A.closed||B.closed)closedN++;else truncN++;if(count%10==0)cout.flush();}
 cout<<"TOTAL "<<count<<" meets "<<meetN<<" closed "<<closedN<<" unfinished "<<truncN<<" emitted paths "<<total<<"\n";}

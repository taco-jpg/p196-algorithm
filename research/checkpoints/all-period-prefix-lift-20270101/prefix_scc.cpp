#include <bits/stdc++.h>
using namespace std; using U=__uint128_t; using I=uint32_t; constexpr I BAD=UINT32_MAX;
struct Hash{size_t operator()(U x)const {uint64_t a=x,b=x>>64; a^=b*0x9e3779b97f4a7c15ULL;a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}};
// phase in low two bits; coefficient column i at bit 2+5*i.
int digit(U a,int i){return (a>>(2+5*i))&31;} int phase(U a){return a&3;}
struct Step{bool valid,stock;U y;int l,h,z;};
Step step(U a,int w,int h){int g=phase(a)==0;int B[25],v=h;for(int i=w-1;i>=0;i--){int x=digit(a,i)+v;B[i]=x%10;v=x/10;}if(v!=g)return {false,false,0,0,0,0};int l=0,z=g; U y=(phase(a)+1)%4;for(int i=0;i<w;i++){int x=digit(a,i)+l;int A=x%10;l=x/10;int q=A+(g?z:B[i]);y|=U(q)<<(2+5*i);z=B[i];}return {digit(y,0)>0,h==1-l&&(!g||z==9*l),y,l,h,z};}
void show(U a,int w){cout<<phase(a)<<":";for(int i=0;i<w;i++)cout<<" "<<digit(a,i);}
int main(int argc,char**argv){int maxw=argc>1?atoi(argv[1]):15;size_t limit=argc>2?stoull(argv[2]):2000000;assert(maxw<=25);vector<U> prev;for(int p=0;p<4;p++)prev.push_back(p);
for(int w=1;w<=maxw;w++){
 if(prev.size()*19ULL>limit){cout<<"CAP before width "<<w<<" candidate upper "<<prev.size()*19ULL<<endl;break;}
 vector<U> a;unordered_map<U,I,Hash> ix; ix.reserve(prev.size()*19ULL);for(U x:prev)for(int q=w==1?1:0;q<=18;q++){U y=x|(U(q)<<(2+5*(w-1)));ix.emplace(y,a.size());a.push_back(y);}size_t n=a.size();vector<array<I,2>> adj(n,{BAD,BAD});vector<I> rhead(n,BAD),rnext(2*n,BAD),stock(n,BAD);vector<uint8_t> indeg(n,0),outdeg(n,0),dead(n,0);vector<I> queue;size_t edges=0,stocks=0;
 // use wider indegrees to avoid overflow from many-to-one maps
 vector<uint32_t> indegree(n,0);
 for(I i=0;i<n;i++)for(int h=0;h<2;h++){auto s=step(a[i],w,h);if(!s.valid)continue;auto it=ix.find(s.y);if(it==ix.end())continue;I j=it->second;adj[i][h]=j;outdeg[i]++;indegree[j]++;I e=2*i+h;rnext[e]=rhead[j];rhead[j]=e;edges++;if(s.stock){assert(stock[i]==BAD);stock[i]=j;stocks++;}}
 for(I i=0;i<n;i++)if(!indegree[i]||!outdeg[i]){dead[i]=1;queue.push_back(i);}for(size_t k=0;k<queue.size();k++){I i=queue[k];for(I j:adj[i])if(j!=BAD&&!dead[j]&&!--indegree[j]){dead[j]=1;queue.push_back(j);}for(I e=rhead[i];e!=BAD;e=rnext[e]){I j=e/2;if(!dead[j]&&!--outdeg[j]){dead[j]=1;queue.push_back(j);}}}
 // Exact SCC filter on the surviving directed core (Kosaraju).
 vector<uint8_t> visited(n,0);vector<I> order;vector<pair<I,uint8_t>> stack;
 for(I i=0;i<n;i++)if(!dead[i]&&!visited[i]){visited[i]=1;stack.push_back({i,0});while(!stack.empty()){auto &f=stack.back();if(f.second==2){order.push_back(f.first);stack.pop_back();continue;}I j=adj[f.first][f.second++];if(j!=BAD&&!dead[j]&&!visited[j]){visited[j]=1;stack.push_back({j,0});}}}
 vector<I> component(n,BAD),sizes;vector<I> todo;for(auto it=order.rbegin();it!=order.rend();++it){I i=*it;if(component[i]!=BAD)continue;I c=sizes.size();sizes.push_back(0);component[i]=c;todo.push_back(i);while(!todo.empty()){I j=todo.back();todo.pop_back();sizes[c]++;for(I e=rhead[j];e!=BAD;e=rnext[e]){I k=e/2;if(!dead[k]&&component[k]==BAD){component[k]=c;todo.push_back(k);}}}}
 for(I i=0;i<n;i++)if(!dead[i]&&sizes[component[i]]==1)dead[i]=1;
 prev.clear();size_t coreedges=0,corestock=0;for(I i=0;i<n;i++)if(!dead[i]){prev.push_back(a[i]);for(I j:adj[i])coreedges+=j!=BAD&&!dead[j];if(stock[i]!=BAD&&!dead[stock[i]])corestock++;}
 // cycle detection on stock functional subgraph. Every cycle gives a genuine exterior for arbitrary stock length, not a center.
 vector<I> mark(n,0),dist(n,0);size_t cycles=0;map<int,int> periods;for(I i=0;i<n;i++)if(!dead[i]&&!mark[i]){I j=i,d=0;while(j!=BAD&&!dead[j]&&!mark[j]){mark[j]=i+1;dist[j]=d++;j=stock[j];}if(j!=BAD&&!dead[j]&&mark[j]==i+1){cycles++;int period=d-dist[j];periods[period]++;if(cycles<=3){cout<<"STOCK CYCLE width "<<w<<" period "<<period<<"\n";I k=j;do{show(a[k],w);for(int h=0;h<2;h++){auto s=step(a[k],w,h);if(s.valid&&s.stock)cout<<" port "<<s.l<<s.h<<","<<s.z;}cout<<"\n";k=stock[k];}while(k!=j);}}}
 cout<<"width "<<w<<" candidates "<<n<<" edges "<<edges<<" core "<<prev.size()<<" coreedges "<<coreedges<<" stockedges "<<stocks<<" corestock "<<corestock<<" stockcycles "<<cycles<<" periods";for(auto [p,c]:periods)cout<<" "<<p<<":"<<c;cout<<endl;if(prev.empty())break;
}}

#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using Q=uint64_t;
struct Edge{U to;array<uint8_t,8> x;};
struct V{U key;int par;array<uint8_t,8> parx;vector<Edge> e;};
vector<V> vs;vector<int> comp,revmap;vector<U> use;vector<vector<Edge>> adj;
// exact 8-clock original carry state: L[8], H[8], delayed digits for growth t=0,2,4,6.
int low(U key,int t){return (key>>t)&1;}int high(U key,int t){return (key>>(8+t))&1;}int lag(U key,int t){return (key>>(16+4*(t/2)))&15;}
U pack(int L,int H,int Y){return U(L)|(U(H)<<8)|(U(Y)<<16);}
template<class Emit>void col(U k,bool first,Emit&&emit){array<uint8_t,8>x;for(int q0=(first?17:0);q0<=(first?17:18);q0++){
 auto go=[&](auto&& self,int t,int q,int L,int H,int Y)->void{if(t==8){if(q==q0)emit(pack(L,H,Y),x);return;}if(first&&q!=(t%2?8:17))return;x[t]=q;for(int b=0;b<=1;b++){if((q+b)/10!=high(k,t))continue;int a=q+low(k,t),z=q+b;int q1=a%10+(t%2?z%10:lag(k,t));self(self,t+1,q1,L|((a/10)<<t),H|(b<<t),Y|(t%2?0:((z%10)<<(4*(t/2)))));}};go(go,0,q0,0,0,0);
 }}
void graph(){unordered_map<U,U> ids;U root=pack(0,0x55,0x1111);ids[root]=0;vs.push_back({root,-1,{},{}});for(U i=0;i<vs.size();i++){vector<Edge> e;col(vs[i].key,i==0,[&](U k,array<uint8_t,8>x){U j;auto it=ids.find(k);if(it==ids.end()){j=vs.size();ids.emplace(k,j);vs.push_back({k,int(i),x,{}});}else j=it->second;e.push_back({j,x});});sort(e.begin(),e.end(),[](auto&a,auto&b){return tie(a.to,a.x)<tie(b.to,b.x);});e.erase(unique(e.begin(),e.end(),[](auto&a,auto&b){return a.to==b.to&&a.x==b.x;}),e.end());vs[i].e=move(e);}
 size_t N=vs.size(),E=0;vector<vector<U>> pred(N);for(U i=0;i<N;i++)for(auto&e:vs[i].e){pred[e.to].push_back(i);E++;}vector<uint8_t> seen(N);vector<U> order;for(U i=0;i<N;i++){if(seen[i])continue;vector<pair<U,size_t>> st{{i,0}};seen[i]=1;while(!st.empty()){auto [v,j]=st.back();if(j<vs[v].e.size()){st.back().second++;U w=vs[v].e[j].to;if(!seen[w]){seen[w]=1;st.push_back({w,0});}}else{order.push_back(v);st.pop_back();}}}comp.assign(N,-1);vector<vector<U>> comps;for(auto it=order.rbegin();it!=order.rend();++it){U i=*it;if(comp[i]!=-1)continue;int c=comps.size();comps.push_back({i});comp[i]=c;for(size_t j=0;j<comps.back().size();j++)for(U w:pred[comps.back()[j]])if(comp[w]==-1){comp[w]=c;comps.back().push_back(w);}}
 revmap.assign(N,-1);vector<size_t> sizes;for(auto&c:comps){bool cyclic=c.size()>1;for(auto&e:vs[c[0]].e)if(e.to==c[0])cyclic=true;if(!cyclic)continue;sizes.push_back(c.size());for(U v:c){revmap[v]=use.size();use.push_back(v);}}adj.resize(use.size());for(U i=0;i<use.size();i++)for(auto&e:vs[use[i]].e)if(comp[e.to]==comp[use[i]])adj[i].push_back({U(revmap[e.to]),e.x});cout<<"head-root reachable="<<N<<" labeled edges="<<E<<" cyclic SCC sizes=";for(auto s:sizes)cout<<s<<",";cout<<" total cyclic vertices="<<use.size()<<endl;
}
using W=__uint128_t;int T,D,K;Q M,pow19[12];
struct Hash{size_t operator()(W k)const{return (Q(k)*0x9e3779b97f4a7c15ULL)^(Q(k>>64)*0xc2b2ae3d27d4eb4fULL);}};
int L(W k,int t){return (k>>t)&1;}int H(W k,int t){return (k>>(T+t))&1;}int Y(W k,int t){return (k>>(2*T+4*(t/2)))&15;}
W repeatkey(U k){W x=0;for(int t=0;t<T;t++){x|=W(low(k,t%8))<<t;x|=W(high(k,t%8))<<(T+t);if(t%2==0)x|=W(lag(k,t%8))<<(2*T+4*(t/2));}return x;}
struct LEdge{W next;uint8_t q0,qend;};
struct Term{int c0,cend;Q tail;};
struct Pair{Q a,b;bool operator<(Pair const&o)const{return tie(a,b)<tie(o.a,o.b);}bool operator==(Pair const&o)const{return a==o.a&&b==o.b;}};
uint64_t nodes,finishes,rawedges;vector<Pair> ee;
struct Strip{U v[9];W key[9];array<uint8_t,8>x[8];int adv[33];bool odd;};
Q id(U v,Q q,int c){return (Q(v)*11+c+1)*M+q;}
// At an already exposed exterior cut, exact phase-specific carry/lag agreement.
bool portok(Strip const&s,int j,W k){if(j>D)return true;for(int t=0;t<T;t++)if(j<=s.adv[t]){W p=s.key[j];if(L(p,t)!=L(k,t)||H(p,t)!=H(k,t)||(t%2==0&&Y(p,t)!=Y(k,t)))return false;}return true;}
template<class Emit>void local(Strip const* s,int j,W k,Emit&&emit){for(int q0=0;q0<=18;q0++){auto go=[&](auto&&self,int t,int q,W next)->void{if(t==T){if(!s||j>=D||q==s->x[j][0])emit(LEdge{next,uint8_t(q0),uint8_t(q)});return;}int lo=L(k,t),hi=H(k,t);bool fixed=s&&j<s->adv[t];if(fixed&&q!=s->x[j][t%8])return;int b0=fixed?H(s->key[j+1],t):0,b1=fixed?b0:1;for(int b=b0;b<=b1;b++){if((q+b)/10!=hi)continue;int a=q+lo,z=q+b;int q1=a%10+(t%2?z%10:Y(k,t));W nk=next|(W(a/10)<<t)|(W(b)<<(T+t));if(t%2==0)nk|=W(z%10)<<(2*T+4*(t/2));self(self,t+1,q1,nk);}};go(go,0,q0,0);}}
vector<Term> terminal(W k,bool odd){vector<Term> out;for(int c0=odd?0:-1;c0<=(odd?9:-1);c0++){int c=c0,n=0,q[10];bool good=true;for(int t=0;t<T;t++){int l=L(k,t),g=1-t%2,A[10],B[10],z[10];for(int i=0;i<n;i++){int x=q[i]+l;A[i]=x%10;l=x/10;}int cent=-1;if(c>=0){int x=2*c+l;cent=x%10;l=x/10;}int h=l;for(int i=n-1;i>=0;i--){int x=q[i]+h;B[i]=x%10;h=x/10;}if(h!=H(k,t)){good=false;break;}int y=g?Y(k,t):-1;for(int i=0;i<n;i++)z[i]=A[i]+(g?(i?B[i-1]:y):B[i]);int nc=cent;if(g&&c>=0){z[n]=cent+(n?B[n-1]:y);++n;nc=-1;}else if(g)nc=n?B[n-1]:y;for(int i=0;i<n;i++)q[i]=z[i];c=nc;}if(good){assert(n==D);Q tail=0;for(int i=D-1;i>=0;i--)tail=19*tail+q[i];out.push_back({c0,c,tail});}}return out;}
array<unordered_map<W,vector<Term>,Hash>,2> tt;
array<array<unordered_map<W,uint8_t,Hash>,12>,2> memo;
vector<Term> const& terms(W k,bool odd){auto&mp=tt[odd];auto it=mp.find(k);if(it!=mp.end())return it->second;return mp.emplace(k,terminal(k,odd)).first->second;}
bool can(W k,int rem,bool odd){if(!rem)return !terms(k,odd).empty();auto&mp=memo[odd][rem];auto it=mp.find(k);if(it!=mp.end())return it->second;bool yes=false;local(nullptr,0,k,[&](LEdge e){if(!yes&&can(e.next,rem-1,odd))yes=true;});mp.emplace(k,yes);return yes;}
void walk(Strip const&s,int j,W k,Q src,Q dst){++nodes;if(!portok(s,j,k))return;if(j==K){++finishes;for(auto t:terms(k,s.odd)){ee.push_back({id(s.v[0],src,t.c0),id(s.v[D],dst+pow19[K-D]*t.tail,t.cend)});rawedges++;}return;}if(j>=D&&!can(k,K-j,s.odd))return;local(j<D?&s:nullptr,j,k,[&](LEdge e){walk(s,j+1,e.next,src+pow19[j]*e.q0,dst+(j>=D?pow19[j-D]*e.qend:0));});}
void gen(int k,int start,int end,string fn){K=k;M=1;pow19[0]=1;for(int i=0;i<K;i++){M*=19;pow19[i+1]=M;}nodes=finishes=rawedges=0;ee.clear();for(auto&a:tt)a.clear();for(auto&a:memo)for(auto&b:a)b.clear();for(U a=start;a<(U)end;a++){Strip s{};s.v[0]=a;s.key[0]=repeatkey(vs[use[a]].key);auto path=[&](auto&&self,int j)->void{if(j==D){for(int odd=0;odd<=1;odd++){s.odd=odd;int p=odd;s.adv[0]=0;for(int t=0;t<T;t++){int g=1-t%2;s.adv[t+1]=s.adv[t]+(g&&p);p^=g;}assert(s.adv[T]==D);walk(s,0,s.key[0],0,0);}return;}for(auto&e:adj[s.v[j]]){s.v[j+1]=e.to;s.key[j+1]=repeatkey(vs[use[e.to]].key);s.x[j]=e.x;self(self,j+1);}};path(path,0);}sort(ee.begin(),ee.end());ee.erase(unique(ee.begin(),ee.end()),ee.end());cout<<"T="<<T<<" K="<<K<<" vertices="<<start<<".."<<end<<" nodes="<<nodes<<" terminal walks="<<finishes<<" rawedges="<<rawedges<<" unique="<<ee.size()<<" termcache="<<tt[0].size()+tt[1].size()<<endl;ofstream o(fn,ios::binary);for(auto p:ee)o.write((char*)&p,sizeof p);}
int main(int argc,char**argv){T=atoi(argv[1]);D=T/4;int w=atoi(argv[2]);assert(T>=8&&T<=32&&T%8==0&&w>=D&&w<=10);graph();int a=argc>3?atoi(argv[3]):0,b=argc>4?atoi(argv[4]):int(use.size());gen(w,a,b,argc>5?argv[5]:"edges.bin");}

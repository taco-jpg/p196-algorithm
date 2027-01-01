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
int K;U M;Q N;vector<uint8_t> status;uint64_t traversed,edges;struct S{U v,q;int c;}; // c=-1 even, true digit otherwise
Q id(S s){return ((Q)s.v*11+s.c+1)*M+s.q;}S decode(Q k){int c=(k/M)%11-1;return {U(k/M/11),U(k%M),c};}
// For one exact clock use the actual terminal to determine required high carry.
// The cap has fixed K pairs. Advance the exterior cut exactly when the true pair count increases.
template<class Emit>void clockstep(S s,int t,Emit&&emit){U k=vs[use[s.v]].key;int l=low(k,t),g=1-t%2,c=s.c,qs[10],A[10],B[10],z[11];U q=s.q;for(int i=0;i<K;i++){qs[i]=q%19;q/=19;int x=qs[i]+l;A[i]=x%10;l=x/10;}int cent=-1;if(c>=0){int x=2*c+l;cent=x%10;l=x/10;}int h=l;for(int i=K-1;i>=0;i--){int x=qs[i]+h;B[i]=x%10;h=x/10;}if(h!=high(k,t))return;int y=g?lag(k,t):-1;for(int i=0;i<K;i++)z[i]=A[i]+(g?(i?B[i-1]:y):B[i]);int nc=cent;if(g&&c>=0){z[K]=cent+(K?B[K-1]:y);nc=-1;U q1=0;for(int i=K;i>=1;i--)q1=q1*19+z[i];for(auto&e:adj[s.v])if(e.x[(t+1)%8]==z[0])emit(S{e.to,q1,nc});}else{if(g)nc=K?B[K-1]:y;U q1=0;for(int i=K-1;i>=0;i--)q1=q1*19+z[i];emit(S{s.v,q1,nc});}}
vector<Q> macro(Q v){vector<Q> out;auto go=[&](auto&&self,S s,int t)->void{if(t==8){out.push_back(id(s));return;}clockstep(s,t,[&](S x){self(self,x,t+1);});};go(go,decode(v),0);sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return out;}
void shows(Q v){S s=decode(v);cout<<"v="<<s.v<<" key="<<vs[use[s.v]].key<<" center="<<s.c<<" q=";for(int i=0;i<K;i++){cout<<s.q%19<<",";s.q/=19;}cout<<endl;}
void positive(vector<Q>cy){cout<<"FULL PHYSICAL RETURN macro_laps="<<cy.size()<<" ordinary_clocks="<<8*cy.size()<<" pairs_gained="<<2*cy.size()<<endl;for(Q v:cy)shows(v); // root path, full trace recoverable by clockstep
 U v=use[decode(cy[0]).v];vector<int> p;while(vs[v].par>=0){p.push_back(vs[v].parx[0]);v=vs[v].par;}reverse(p.begin(),p.end());cout<<"seed exterior=";for(int x:p)cout<<x<<",";cout<<endl;
 // Any initial cap is realized by choosing high digit min(9,q), low q-high; q0=17 odd.
 S s=decode(cy[0]);U q=s.q;for(int i=0;i<K;i++){p.push_back(q%19);q/=19;}string a,b;for(int x:p){int h=min(9,x);a+=char('0'+h);b+=char('0'+x-h);}reverse(b.begin(),b.end());cout<<"finite seed="<<a<<(s.c<0?string():string(1,char('0'+s.c)))<<b<<endl;
}
bool search(int w){K=w;M=1;for(int i=0;i<K;i++)M*=19;N=Q(use.size())*11*M;status.assign(N,0);traversed=edges=0;for(Q v=0;v<N;v++){if(status[v])continue;struct F{Q v;vector<Q> out;size_t i;};vector<F> st;auto add=[&](Q z){status[z]=1;auto o=macro(z);traversed++;edges+=o.size();st.push_back({z,move(o),0});};add(v);while(!st.empty()){auto &f=st.back();if(f.i==f.out.size()){status[f.v]=2;st.pop_back();continue;}Q u=f.out[f.i++];if(status[u]==2)continue;if(status[u]==1){vector<Q>cy;bool on=false;for(auto &e:st){if(e.v==u)on=true;if(on)cy.push_back(e.v);}assert(!cy.empty());positive(cy);return true;}add(u);}}
 cout<<"K="<<K<<" exact macro states="<<N<<" visited="<<traversed<<" macro edges="<<edges<<" no cycle"<<endl;return false;}
int main(int argc,char**argv){int w=argc>1?atoi(argv[1]):2;if(w<0||w>7)return 2;graph();for(int k=0;k<=w;k++)if(search(k))return 0;}

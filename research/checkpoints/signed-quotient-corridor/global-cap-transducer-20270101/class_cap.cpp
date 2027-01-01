// Whole-word, unbounded-cap fixed-cap renewal on the strict GFGFGFGF
// recurrent prefix graph. Reuses the literal prior head and carry relation.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using V=vector<int>;
constexpr int T=8;int g[T]={1,0,1,0,1,0,1,0};
int head[8][3]={{17,5,0},{8,13,5},{17,6,11},{8,14,8},{17,8,17},{8,16,16},{17,13,14},{8,12,9}};
struct E{int s,y;};vector<E> one[2][40][19];
void init(){for(int g=0;g<2;g++)for(int s=0;s<40;s++)for(int q=0;q<19;q++){int l=s/20,h=s/10%2,d=s%10;if(!g&&d)continue;for(int b=0;b<2;b++)if((q+b)/10==h){int u=(q+l)%10,v=(q+b)%10;one[g][s][q].push_back({20*((q+l)/10)+10*b+(g?v:0),u+(g?d:v)});}}}
int get(U s,int i){return (s>>(6*i))&63;}
U start(){U s=0;for(int i=0;i<T;i++)s|=U(g[i]?11:0)<<(6*i);return s;}
struct Arc{U t;int x,y;};
int mode=0;
int cls(int x){return mode==6?x%9:mode==7?x%10:mode==8?(x>=10):x;}
bool match(int want,int actual){return want<19?want==actual:want-19==cls(actual);}
void rec(U s,int i,int x,int q,U t,vector<Arc>&a,int col,int wanted){if(i==T){if(match(wanted,q))a.push_back({t,x,q});return;}if(col<3&&q!=head[i][col])return;for(auto e:one[g[i]][get(s,i)][q])rec(s,i+1,x,e.y,t|(U(e.s)<<(6*i)),a,col,wanted);}
struct VH{size_t operator()(vector<U>const&a)const{U h=0;for(U x:a)h=(h^x)*0x9e3779b97f4a7c15ULL;return h;}};
struct Graph{vector<vector<U>>sets;vector<array<int,19>>next;vector<V>reps;V component;vector<V>members;vector<bool>cyclic;};
Graph build(){Graph G;auto&sets=G.sets;auto&next=G.next;auto&reps=G.reps;vector<U>cur={start()};for(int col=0;col<3;col++){vector<U>nxt;for(U s:cur){vector<Arc>a;int x=head[0][col];rec(s,0,x,x,0,a,col,x);for(auto e:a)nxt.push_back(e.t);}sort(nxt.begin(),nxt.end());nxt.erase(unique(nxt.begin(),nxt.end()),nxt.end());cur=move(nxt);}sets={cur};reps={{head[0][0],head[0][1],head[0][2]}};unordered_map<vector<U>,int,VH>ids;ids[cur]=0;
for(size_t i=0;i<sets.size();i++){array<vector<U>,19>a;for(U s:sets[i])for(int x=0;x<19;x++){vector<Arc>b;rec(s,0,x,x,0,b,3,x);for(auto e:b)a[x].push_back(e.t);}array<int,19>row;row.fill(-1);for(int x=0;x<19;x++){auto&v=a[x];if(v.empty())continue;sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());auto it=ids.find(v);if(it==ids.end()){int j=sets.size();ids[v]=j;sets.push_back(v);auto r=reps[i];r.push_back(x);reps.push_back(move(r));row[x]=j;}else row[x]=it->second;}next.push_back(row);}
int n=sets.size();V order;vector<char>vis(n);vector<V>rev(n);for(int i=0;i<n;i++)for(int j:next[i])if(j>=0)rev[j].push_back(i);function<void(int)>dfs=[&](int i){if(vis[i])return;vis[i]=1;for(int j:next[i])if(j>=0)dfs(j);order.push_back(i);};for(int i=0;i<n;i++)dfs(i);G.component.assign(n,-1);reverse(order.begin(),order.end());function<void(int,int)>back=[&](int i,int c){if(G.component[i]>=0)return;G.component[i]=c;G.members[c].push_back(i);for(int j:rev[i])back(j,c);};for(int i:order)if(G.component[i]<0){int c=G.members.size();G.members.emplace_back();back(i,c);}G.cyclic.resize(G.members.size());for(size_t c=0;c<G.members.size();c++){if(G.members[c].size()>1)G.cyclic[c]=1;else{int i=G.members[c][0];for(int j:next[i])if(i==j)G.cyclic[c]=1;}}return G;}
int sigma(int x){if(mode>=6)return 19+cls(x);if(mode==1)return 18-x;if(mode==2)return x==9?9:(x<9?x+10:x-10);if(mode==3)return x==18?18:(x<9?x+9:x-9);if(mode==4)return x==0?0:(x<=9?x+9:x-9);if(mode==5)return x==18?18:9*(x/9)+(2*(x%9))%9;return x;}
constexpr U PORT=(U(1)<<48)-1;
U key(U s,int a,int b){return s|(U(a)<<48)|(U(b)<<54);}
int qa(U k){return (k>>48)&63;}int qb(U k){return (k>>54)&63;}
// returns the set of true terminal choices: 0 even, 1..10 odd center 0..18.
int terminal(U k){U s=k&PORT;int out=0;for(int c0=-1;c0<=18;c0+=(c0==-1?1:2)){V tail;int c=c0;bool ok=true;for(int t=0;t<T;t++){V q=tail;if(c>=0)q.push_back(c);q.insert(q.end(),tail.rbegin(),tail.rend());int a=get(s,t),l=a/20,h=a/10%2,d=a%10;V dig;for(int x:q){int z=x+l;dig.push_back(z%10);l=z/10;}if(l!=h){ok=false;break;}if(g[t])dig.push_back(d);int n=dig.size();tail.clear();for(int j=0;j<n/2;j++)tail.push_back(dig[j]+dig[n-1-j]);c=n%2?2*dig[n/2]:-1;}if(ok&&c==c0&&tail.size()==2&&match(qa(k),tail[0])&&match(qb(k),tail[1]))out|=1<<(c0<0?0:c0/2+1);}return out;}
struct PE{int from,to,a,b;V starts;int accept=0;};
struct State{U k;int first=-1;uint16_t term=0,live=0;};
struct Rev{int from,next;};
int main(int argc,char**argv){mode=argc>2?atoi(argv[2]):0;init();Graph G=build();int n=G.sets.size(),cyc=0;for(int i=0;i<n;i++)cyc+=G.cyclic[G.component[i]];cout<<"mode "<<mode<<" graph "<<n<<" cyclic "<<cyc<<endl;vector<State>S;unordered_map<U,int>ids;vector<Rev>reverse;vector<PE>P;int cap=argc>1?atoi(argv[1]):2000000;bool over=false;auto add=[&](U k){auto it=ids.find(k);if(it!=ids.end())return it->second;if((int)S.size()>=cap){over=true;return -1;}int j=S.size();ids[k]=j;S.push_back({k});return j;};
for(int i=0;i<n;i++)if(G.cyclic[G.component[i]])for(int a=0;a<19;a++){int j=G.next[i][a];if(j<0||G.component[i]!=G.component[j])continue;for(int b=0;b<19;b++){int h=G.next[j][b];if(h<0||G.component[i]!=G.component[h])continue;PE e{i,h,a,b,{}};for(U s:G.sets[i]){int k=add(key(s,a,b));if(k>=0)e.starts.push_back(k);}P.push_back(move(e));}}
int seeds=S.size();cout<<"prefix edges "<<P.size()<<" initial NFA states "<<seeds<<endl;long long arcs=0;for(int i=0;i<(int)S.size()&&!over;i++){U k=S[i].k;S[i].term=terminal(k);int a=qa(k),b=qb(k);U s=k&PORT;for(int x=0;x<19;x++){vector<Arc>es;rec(s,0,x,x,0,es,3,a);for(auto e:es){int j=add(key(e.t,b,sigma(x)));if(j<0)break;arcs++;reverse.push_back({i,S[j].first});S[j].first=reverse.size()-1;}}if(i%100000==99999)cerr<<"expanded "<<i+1<<" states "<<S.size()<<" arcs "<<arcs<<endl;}
cout<<"NFA states "<<S.size()<<" arcs "<<arcs<<" "<<(over?"CAP":"COMPLETE")<<endl;if(over)return 0;
V Q;for(int i=0;i<(int)S.size();i++)if(S[i].term){S[i].live=S[i].term;Q.push_back(i);}int nt=Q.size();for(int z=0;z<(int)Q.size();z++){int i=Q[z];for(int r=S[i].first;r>=0;r=reverse[r].next){int j=reverse[r].from;int v=S[j].live|S[i].live;if(v!=S[j].live){S[j].live=v;Q.push_back(j);}}}int live=0;for(auto s:S)live+=s.live!=0;cout<<"term "<<nt<<" live "<<live<<endl;int nonempty=0;array<int,11>em{},surv{};for(auto &e:P){for(int i:e.starts)e.accept|=S[i].live;nonempty+=e.accept!=0;for(int c=0;c<11;c++)em[c]+=(e.accept>>c)&1;}cout<<"nonempty edges "<<nonempty<<" terminal-specific ";for(int x:em)cout<<x<<",";cout<<endl;
for(int c=0;c<11;c++){vector<V>rev(n);V deg(n);for(auto&e:P)if((e.accept>>c)&1){deg[e.from]++;rev[e.to].push_back(e.from);}V q;for(int i=0;i<n;i++)if(!deg[i])q.push_back(i);for(int k=0;k<(int)q.size();k++)for(int j:rev[q[k]])if(!--deg[j])q.push_back(j);surv[c]=n-q.size();}cout<<"surviving vertices by terminal ";for(int x:surv)cout<<x<<",";cout<<endl;
for(auto&e:P)if(e.accept)cout<<"edge "<<e.from<<" "<<e.to<<" "<<e.a<<" "<<e.b<<" "<<e.accept<<"\n";
}

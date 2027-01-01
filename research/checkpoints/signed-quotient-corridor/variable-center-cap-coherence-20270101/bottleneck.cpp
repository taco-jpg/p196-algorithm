// Whole-word cap renewal with variable true center. Strict GFGFGFGF.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using V=vector<int>;using Mask=__uint128_t;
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
int n=sets.size();V order;vector<char>vis(n);vector<V>rev(n);for(int i=0;i<n;i++)for(int j:next[i])if(j>=0)rev[j].push_back(i);function<void(int)>dfs=[&](int i){if(vis[i])return;vis[i]=1;for(int j:next[i])if(j>=0)dfs(j);order.push_back(i);};for(int i=0;i<n;i++)dfs(i);G.component.assign(n,-1);reverse(order.begin(),order.end());
function<void(int,int)>visit=[&](int i,int c){if(G.component[i]>=0)return;G.component[i]=c;G.members[c].push_back(i);for(int j:rev[i])visit(j,c);};for(int i:order)if(G.component[i]<0){int c=G.members.size();G.members.emplace_back();visit(i,c);}G.cyclic.resize(G.members.size());for(size_t c=0;c<G.members.size();c++){if(G.members[c].size()>1)G.cyclic[c]=1;else{int i=G.members[c][0];for(int j:next[i])if(i==j)G.cyclic[c]=1;}}return G;}
int sigma(int x){if(mode>=6)return 19+cls(x);if(mode==1)return 18-x;if(mode==2)return x==9?9:(x<9?x+10:x-10);if(mode==3)return x==18?18:(x<9?x+9:x-9);if(mode==4)return x==0?0:(x<=9?x+9:x-9);if(mode==5)return x==18?18:9*(x/9)+(2*(x%9))%9;return x;}
constexpr U PORT=(U(1)<<48)-1;
U key(U s,int a,int b){return s|(U(a)<<48)|(U(b)<<54);}
int qa(U k){return (k>>48)&63;}int qb(U k){return (k>>54)&63;}
// Bit 0 is even -> even. Bits 1+10*i+j are odd center digits i -> j.
Mask terminal(U k){U s=k&PORT;Mask out=0;for(int c0=-1;c0<=18;c0+=(c0==-1?1:2)){int tail[8],len=0,c=c0;bool ok=true;for(int t=0;t<T;t++){int a=get(s,t),l=a/20,h=a/10%2,d=a%10,dig[8],n=0;for(int j=0;j<len;j++){int z=tail[j]+l;dig[n++]=z%10;l=z/10;}if(c>=0){int z=c+l;dig[n++]=z%10;l=z/10;}for(int j=len-1;j>=0;j--){int z=tail[j]+l;dig[n++]=z%10;l=z/10;}if(l!=h){ok=false;break;}if(g[t])dig[n++]=d;len=n/2;for(int j=0;j<len;j++)tail[j]=dig[j]+dig[n-1-j];c=n%2?2*dig[n/2]:-1;}if(ok&&len==2&&match(qa(k),tail[0])&&match(qb(k),tail[1])){assert((c0<0)==(c<0));out|=Mask(1)<<(c0<0?0:1+10*(c0/2)+c/2);}}return out;}
struct PE{int from,to,a,b;V starts;Mask accept=0;};
struct State{U k;int first=-1;};struct Rev{int from,next;};
int main(int argc,char**argv){mode=argc>2?atoi(argv[2]):0;init();Graph G=build();int n=G.sets.size(),cyc=0;for(int i=0;i<n;i++)cyc+=G.cyclic[G.component[i]];cout<<"mode "<<mode<<" graph "<<n<<" cyclic "<<cyc<<endl;vector<State>S;unordered_map<U,int>ids;vector<Rev>reverse;vector<PE>P;int cap=argc>1?atoi(argv[1]):2000000;bool over=false;auto add=[&](U k){auto it=ids.find(k);if(it!=ids.end())return it->second;if((int)S.size()>=cap){over=true;return -1;}int j=S.size();ids[k]=j;S.push_back({k});return j;};
for(int i=0;i<n;i++)if(G.cyclic[G.component[i]])for(int a=0;a<19;a++){int j=G.next[i][a];if(j<0||G.component[i]!=G.component[j])continue;for(int b=0;b<19;b++){int h=G.next[j][b];if(h<0||G.component[i]!=G.component[h])continue;if(!((i==2342&&h==2620)||(i==3937&&h==4347)||(i==2620&&h==2895)||(i==4347&&h==1587)))continue;PE e{i,h,a,b,{}};for(U s:G.sets[i]){int k=add(key(s,a,b));if(k>=0)e.starts.push_back(k);}P.push_back(move(e));}}
int seeds=S.size();cout<<"prefix edges "<<P.size()<<" initial NFA states "<<seeds<<endl;long long arcs=0;vector<pair<int,Mask>>terms;for(int i=0;i<(int)S.size()&&!over;i++){U k=S[i].k;Mask m=terminal(k);if(m)terms.push_back({i,m});int a=qa(k),b=qb(k);U s=k&PORT;vector<Arc>es;for(int x=0;x<19;x++){es.clear();rec(s,0,x,x,0,es,3,a);for(auto e:es){int j=add(key(e.t,b,sigma(x)));if(j<0)break;arcs++;reverse.push_back({i,S[j].first});S[j].first=reverse.size()-1;}}if(i%1000000==999999)cerr<<"expanded "<<i+1<<" states "<<S.size()<<" arcs "<<arcs<<endl;}
cout<<"NFA states "<<S.size()<<" arcs "<<arcs<<" "<<(over?"CAP":"COMPLETE")<<endl;if(over)return 0;
ids.clear();ids.rehash(0);vector<Mask>live(S.size());V Q;vector<uint8_t>inQ(S.size());for(auto [i,m]:terms){live[i]=m;Q.push_back(i);inQ[i]=1;}int nt=Q.size();for(size_t z=0;z<Q.size();z++){int i=Q[z];inQ[i]=0;for(int r=S[i].first;r>=0;r=reverse[r].next){int j=reverse[r].from;Mask v=live[j]|live[i];if(v!=live[j]){live[j]=v;if(!inQ[j]){Q.push_back(j);inQ[j]=1;}}}}int lc=0;for(auto m:live)lc+=m!=0;cout<<"term "<<nt<<" live "<<lc<<endl;
// Serialize only useful states, including exact input and emitted column labels.
vector<int>rid(S.size(),-1);int count=0;for(int i=0;i<(int)S.size();i++)if(live[i])rid[i]=count++;
unordered_map<U,int>useful;useful.reserve(count*2);for(int i=0;i<(int)S.size();i++)if(rid[i]>=0)useful[S[i].k]=rid[i];
ofstream file("live"+to_string(mode)+".txt");file<<"states "<<count<<"\n";
for(auto &e:P)for(int i:e.starts)if(rid[i]>=0)file<<"start "<<e.from<<" "<<e.to<<" "<<rid[i]<<"\n";
for(int i=0;i<(int)S.size();i++)if(rid[i]>=0){U k=S[i].k;Mask m=terminal(k);for(int c=0;c<101;c++)if((m>>c)&1){int c0=c==0?0:1+(c-1)/10,c1=c==0?0:1+(c-1)%10;file<<"term "<<rid[i]<<" "<<c0<<" "<<c1<<"\n";}int a=qa(k),b=qb(k);U s=k&PORT;vector<Arc>es;for(int x=0;x<19;x++){es.clear();rec(s,0,x,x,0,es,3,a);for(auto e:es){auto it=useful.find(key(e.t,b,sigma(x)));if(it!=useful.end())file<<"arc "<<rid[i]<<" "<<it->second<<" "<<x<<" "<<e.y<<"\n";}}}
cout<<"live serialization complete "<<count<<endl;
}

#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int off[16],g[16];
struct E{U s;int q;};
vector<E> ed;int a0;U s0;bool first;
void rec(int t,int a,U next){
 if(t==16){if(a==a0)ed.push_back({next,a0});return;}
 if(a<0||a>18||(first&&!a))return;
 int v=(s0>>off[t])&(g[t]?63:3),l=v&1,h=(v>>1)&1,d=v>>2;
 int lp=(a+l)/10,u=(a+l)%10;
 for(int b=0;b<2;b++)if((a+b)/10==h){
  int w=(a+b)%10;
  rec(t+1,u+(g[t]?d:w),next|(U(lp|(b<<1)|(g[t]?w<<2:0))<<off[t]));
 }
}
vector<E> edges(U s,bool f=false,int only=-1){
 s0=s;first=f;ed.clear();
 for(a0=(only<0?int(f):only);a0<=(only<0?18:only);a0++)rec(0,a0,0);
 sort(ed.begin(),ed.end(),[](E a,E b){return tie(a.s,a.q)<tie(b.s,b.q);});
 ed.erase(unique(ed.begin(),ed.end(),[](E a,E b){return a.s==b.s&&a.q==b.q;}),ed.end());
 return ed;
}
int main(){int p=0;U root=0;for(int t=0;t<16;t++){g[t]=t%4==0;off[t]=p;p+=g[t]?6:2;root|=(U(g[t]*6)<<off[t]);}
 map<U,pair<int,int>> term;ifstream f("r16terminal.txt");U x;int a,b;while(f>>x>>a>>b)term[x]={a,b};
 unordered_map<U,pair<U,int>> pred;deque<U> todo;for(auto e:edges(root,true))if(pred.emplace(e.s,make_pair(root,e.q)).second)todo.push_back(e.s);
 vector<U> hits;size_t n=0,ne=0; size_t nroot=todo.size(); unordered_map<U,int> depth; for(U x:todo)depth[x]=1; int maxd=0; U maxs=0; size_t extra=0;
 while(!todo.empty()){U s=todo.front();todo.pop_front();n++;if(depth[s]>maxd){maxd=depth[s];maxs=s;}if(term.count(s))hits.push_back(s);
  auto es=edges(s);ne+=es.size();for(auto e:es)if(pred.emplace(e.s,make_pair(s,e.q)).second){todo.push_back(e.s);depth[e.s]=depth[s]+1;}else extra++;
 }
 cout<<"roots "<<nroot<<" extra edges "<<extra<<" max depth "<<maxd<<"\n"; vector<int> longw; for(U y=maxs;y!=root;){auto [r,q]=pred.at(y);longw.push_back(q);y=r;}reverse(longw.begin(),longw.end()); for(int q:longw)cout<<q<<",";cout<<endl;
 cout<<"head states "<<n<<" edges "<<ne<<" terminal intersections "<<hits.size()<<endl;
 for(U s:hits){vector<int> w;U y=s;while(y!=root){auto [r,q]=pred.at(y);w.push_back(q);y=r;}reverse(w.begin(),w.end());auto [a,b]=term.at(s);cout<<s<<" cap ";for(int q:w)cout<<q<<",";cout<<" append "<<a<<","<<b<<"\n";}
 unordered_map<U,vector<U>> adj;size_t et=0;for(U s:hits){auto [a,b]=term.at(s);for(auto e:edges(s,false,a)){U v=e.s;for(auto ee:edges(v,false,b))if(term.count(ee.s)){assert(pred.count(ee.s));adj[s].push_back(ee.s);et++;}}}
 cout<<"append edges "<<et<<"\n";unordered_map<U,int> color;vector<U> stack;function<void(U)> dfs=[&](U u){color[u]=1;stack.push_back(u);for(U v:adj[u]){if(color[v]==1){cout<<"CYCLE ";auto it=find(stack.begin(),stack.end(),v);for(;it!=stack.end();it++)cout<<*it<<",";cout<<v<<endl;}else if(!color[v])dfs(v);}stack.pop_back();color[u]=2;};for(U u:hits)if(!color[u])dfs(u);
}

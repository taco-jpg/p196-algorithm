#include <bits/stdc++.h>
using namespace std;using U=uint32_t;
const string L0="0111100010000111";
struct E {unsigned char q,s;};
vector<E> ft[2][40][19],bt[2][40][19]; U fm[2][40][19],bm[2][40][19];
int code(int l,int h,int d){return 20*l+10*h+d;}
void prep(){for(int g=0;g<2;g++)for(int s=0;s<40;s++)for(int q=0;q<19;q++){
 int l=s/20,h=(s/10)%2,d=s%10; if(!g&&d)continue;
 int ll=(q+l)/10,lo=(q+l)%10;
 for(int b=0;b<2;b++){int hh=(q+b)/10,hi=(q+b)%10;if(hh!=h)continue;int z=lo+(g?d:hi),r=code(ll,b,g?hi:0);ft[g][s][q].push_back({(unsigned char)z,(unsigned char)r});fm[g][s][q]|=1u<<z;bt[g][r][q].push_back({(unsigned char)z,(unsigned char)s});bm[g][r][q]|=1u<<z;}
}}
struct Node{string s;int parent;string q;int depth;};
struct Side{vector<Node>a;unordered_map<string,int> seen;size_t pos=0;};
int main(int argc,char**argv){prep();string cal=argv[1];int scalar0=atoi(argv[2]),T=cal.size(),cap=argc>3?atoi(argv[3]):100000,seconds=argc>4?atoi(argv[4]):3;assert(T<=128);string outer,target;vector<int>G(T);int sc=scalar0;for(int t=0;t<T;t++){int r=sc/10,d=(sc+r)%10;G[t]=cal[t]-'0';outer+=char(code(0,G[t],G[t]));target+=char(code(r,r,G[t]?d:0));sc=2*d;}assert(sc==scalar0);cout<<"calendar="<<cal<<" scalar="<<scalar0<<endl;
 Side f;f.a.push_back({outer,-1,"",0}); // initial root distinguished from an interior cut
 auto start=chrono::steady_clock::now();int mi=-1;uint64_t edges=0;bool limit=false;
 while(f.pos<f.a.size()&&mi<0){
   if(f.a.size()>size_t(cap)||chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-start).count()>=seconds){limit=true;break;}
   int i=f.pos++;string s=f.a[i].s;int depth=f.a[i].depth;
   string p(T,0),qs(T,0);U good[129];
   for(int q0=(i==0);q0<19&&mi<0&&!limit;q0++){
     if(!fm[G[0]][(unsigned char)s[0]][q0])continue;
     good[T]=1u<<q0;for(int t=T-1;t>=0;t--){U w=0;for(int q=(i==0);q<19;q++)if(fm[G[t]][(unsigned char)s[t]][q]&good[t+1])w|=1u<<q;good[t]=w;if(!w){good[0]=0;break;}}
     if(!(good[0]>>q0&1))continue;
     auto dfs=[&](auto&& self,int t,int q)->void{
       if(mi>=0||limit)return;
       if(t==T){edges++;if(f.seen.count(p))return;int j=f.a.size();f.seen[p]=j;f.a.push_back({p,i,qs,depth+1});if(p==target)mi=j;if(f.a.size()>size_t(cap))limit=true;return;}
       qs[t]=q;for(E e:ft[G[t]][(unsigned char)s[t]][q])if(good[t+1]>>e.q&1){p[t]=e.s;self(self,t+1,e.q);if(mi>=0||limit)return;}
     };dfs(dfs,0,q0);
   }
 }
 cout<<(mi>=0?"FOUND":limit?"LIMIT":"EXHAUSTED")<<" T="<<T<<" states="<<f.a.size()<<" expanded="<<f.pos<<" edges="<<edges<<endl;
 if(mi>=0){vector<string>cols;while(f.a[mi].parent>=0){cols.push_back(f.a[mi].q);mi=f.a[mi].parent;}reverse(cols.begin(),cols.end());for(int t=0;t<T;t++){for(auto&q:cols)cout<<int((unsigned char)q[t])<<",";cout<<"\n";}}
}

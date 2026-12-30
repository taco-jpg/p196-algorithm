#include "automata.hpp"
#include "terminals.hpp"
DFA base,s;
struct G{int l,d0,d1; W a,b;};
G images(const W&w){
    vector<int> c;int l=0;
    for(char x:w){int z=(x-97)+l;c.push_back(z%10);l=z/10;}
    G u{l,-2,-2,"",""};
    for(int b=0;b<2;b++){
       int h=b;vector<int> d(w.size());
       for(int i=int(w.size())-1;i>=0;i--){int z=(w[i]-97)+h;d[i]=z%10;h=z/10;}
       W& a=b?u.b:u.a;
       for(int i=0;i<int(w.size());i++)a+=char(97+c[i]+(h?(i?d[i-1]:1):d[i]));
       (b?u.d1:u.d0)=h?(d.empty()?1:d.back()):-1;
    }
    return u;
}
// Exact raw signature including the safety state at every internal vertex.
// A mismatch permits early pruning. No digest is used to identify matches.
uint64_t front(W p){
    uint64_t k=0;
    for(int i=0;i<5;i++){
        auto u=images(p);
        k=k*1500+(((s.run(p)*2+u.l)*12+u.d0+1)*12+u.d1+1);
        p=move(u.a);
    }
    return k;
}
int far(const W&p,const W&q,int depth){
  if(p==q)return depth;
  if(!depth)return 0;
  if(s.run(p)!=s.run(q))return 0;
  auto u=images(p),v=images(q);
  if(tie(u.l,u.d0,u.d1)!=tie(v.l,v.d0,v.d1))return 0;
  int k=far(u.a,v.a,depth-1);
  if(!k)return 1;
  return 1+far(u.b,v.b,k);
}
bool eq(const W&p,const W&q,int depth){
   if(p==q)return true;
   if(!depth)return base.run(p)==base.run(q);
   if(s.run(p)!=s.run(q))return false;
   auto u=images(p),v=images(q);
   if(tie(u.l,u.d0,u.d1)!=tie(v.l,v.d0,v.d1))return false;
   return eq(u.a,v.a,depth-1)&&eq(u.b,v.b,depth-1);
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 ifstream f(argv[1]);if(!read_table(f,base))return 3;s=safe_base();
 auto a=orbit(atoi(argv[2]));int L=atoi(argv[3]),depth=atoi(argv[4]);
 map<uint64_t,vector<int>> groups;
 for(int t=0;t<int(a.size());t++)groups[front(a[t].substr(0,a[t].size()-1))].push_back(t);
 vector<int> hits(depth+1),exam(depth+1);
 long long total=0;
 W q;
 function<void()> rec=[&](){
   if(q.size()){
    total++;
    auto it=groups.find(front(q));
    if(it!=groups.end()){const auto&bucket=it->second;
    array<int,11> dist;dist.fill(-2);
    for(int t:bucket){
      int slot=a[t].back()-65;if(dist[slot]==-1)continue;
      W p=a[t].substr(0,a[t].size()-1);
      int m=far(p,q,depth);if(m<5)continue;
      for(int j=m;j>=5;j--){
        if(hits[j]>=3)continue;
        exam[j]++;
        if(!eq(p,q,j))continue;
        if(dist[slot]==-2)dist[slot]=eventually(q+a[t].back(),85);
        if(dist[slot]==-1)break;
        assert(dist[slot]>=6+j);
        cout<<j+6<<' '<<t<<' '<<q+a[t].back()<<' '<<dist[slot]<<' '<<total<<endl;
        hits[j]++;
      }
    }
   }
   }
   if(q.size()<size_t(L))for(char x=q.empty()?'b':'a';x<='s';x++){q+=x;rec();q.pop_back();}
 };
 rec();cerr<<"prefixes "<<total<<endl;
 for(int i=5;i<=depth;i++)cerr<<6+i<<' '<<hits[i]<<' '<<exam[i]<<'\n';
}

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
bool eq(const W&p,const W&q,int depth){
   if(p==q)return true;
   if(!depth)return base.run(p)==base.run(q);
   if(s.run(p)!=s.run(q))return false;
   auto u=images(p),v=images(q);
   if(tie(u.l,u.d0,u.d1)!=tie(v.l,v.d0,v.d1))return false;
   return eq(u.a,v.a,depth-1)&&eq(u.b,v.b,depth-1);
}

#ifndef FRONT_DEPTH
#define FRONT_DEPTH 8
#endif
constexpr int skip=FRONT_DEPTH;
uint64_t signature(W p,int bit){
   uint64_t k=0;
   for(int i=0;i<skip;i++){
       auto z=images(p);
       k=1223*k+(((s.run(p)*2+z.l)*12+z.d0+1)*12+z.d1+1);
       p=bit?move(z.b):move(z.a);
   }
   return k;
}
// Fixed-depth zero branch for up to eight pair sums on the stack.
uint64_t small(int n,const int *in) {
 int z[9],a[9],b[9];copy(in,in+n,z);
 uint64_t key=0;
 for(int j=0;j<skip;j++){
    int h=0,v=1,l=0,q=0;
    for(int i=0;i<n;i++){
      int x=z[i]+l;a[i]=x%10;l=x/10;q=s.table[q][z[i]];
    }
    for(int i=n;i--;){int x=z[i]+h;b[i]=x%10;h=x/10;v=(z[i]+v)/10;}
    int d0=h?b[n-1]:-1,d1=v?(z[n-1]+1)%10:-1;
    key=1223*key+(((q*2+l)*12+d0+1)*12+d1+1);
    if(h){z[0]=a[0]+1;for(int i=1;i<n;i++)z[i]=a[i]+b[i-1];}
    else for(int i=0;i<n;i++)z[i]=a[i]+b[i];
 }
 return key;
}
int main(int argc,char **argv){
 if(argc!=5)return 2;
 ifstream f(argv[1]);if(!read_table(f,base))return 3;s=safe_base();
 int N=atoi(argv[2]),L=atoi(argv[3]),maxh=atoi(argv[4]);assert(L>=2&&L<=8);
 auto a=orbit(N);
 unordered_map<uint64_t,vector<pair<uint64_t,int>>> index;
 for(int t=0;t<=N;t++){auto p=a[t].substr(0,a[t].size()-1);index[signature(p,0)].emplace_back(signature(p,1),t);}
 int64_t n=1;for(int i=2;i<L;i++)n*=19;
 vector<vector<tuple<int,int,W,int>>> ans(342);
 const auto& table=index;
 #pragma omp parallel for schedule(dynamic,1)
 for(int j=0;j<342;j++){
    int z[9]={1+j/19,j%19};
    for(int64_t t=0;t<n;t++){
       int64_t u=t;for(int i=L-1;i>=2;i--){z[i]=u%19;u/=19;}
       auto key=small(L,z);auto it=table.find(key);
       if(it==table.end()) continue;
       W q;for(int i=0;i<L;i++)q+=97+z[i];
       assert(key==signature(q,0));
       auto k1=signature(q,1);
       for(auto [k,r]:it->second)if(k==k1){
          auto str=q+a[r].back();
          int d=eventually(str,95);if(d<6+skip)continue;
          const W p=a[r].substr(0,a[r].size()-1);
          for(int h=min(maxh,d);h>=skip+6;--h)if(eq(p,q,h-6)){
              ans[j].emplace_back(h,r,str,d);
              #pragma omp critical
              {cerr<<h<<' '<<r<<' '<<str<<' '<<d<<endl;}
          }
       }
    }
 }
 for(auto&g:ans)for(auto [h,r,w,d]:g)cout<<h<<' '<<r<<' '<<w<<' '<<d<<'\n';
}

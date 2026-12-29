#include "automata.hpp"
#include "terminals.hpp"
// Only edges and end slots seen on real positives are enabled initially.
// The first p letters are retained. The last k previous letters are projected.
struct History {
 int p,k,mode;
 char bucket(int x)const{
   switch(mode){
    case 0:return x;
    case 1:return x<9?0:x==9?1:2;
    case 2:return x%2+2*(x>=10);
    case 3:return x%10;
    case 4:return x/3;
    case 5:return x>=10;
    case 6:return (x%3)*2+(x>=10);
    case 7:return x%2;
    case 8:return x<5?0:x<10?1:x<15?2:3;
    case 9:return x==9?2:(x>=10);
    default:throw runtime_error("bad mode");
   }
 }
 DFA fit(const vector<W>&orbit,int lo,int hi)const {
    DFA d;map<W,int> keys;
    auto state=[&](const W&u){
       auto [it,fresh]=keys.emplace(u,keys.size());
       if(fresh){d.table.emplace_back();d.table.back().fill(-1);d.masks.push_back(0);}
       return it->second;
    };
    for(int t=lo;t<=hi;t++){
       W h;int q=state(h);
       for(char c:orbit[t])if(c>='a'){
         int x=c-'a';
         if(int(h.size())<p) h+=c;
         else{
            h+=bucket(x);
            if(int(h.size())>k+p) h.erase(p,1);
         }
         int dest=state(h);
         assert(d.table[q][x]<0||d.table[q][x]==dest);
         d.table[q][x]=dest;q=dest;
       }
       d.masks[q]|=1<<(orbit[t].back()-65);
    }
    int sink=d.table.size();d.table.emplace_back();d.table.back().fill(sink);d.masks.push_back(0);
    for(auto&r:d.table)for(int&v:r)if(v<0)v=sink;
    return d;
 }
};
int main(int argc,char**argv){
 if(argc!=7)return 2;
 int T=atoi(argv[1]),p=atoi(argv[2]),maxk=atoi(argv[3]),kfilter=atoi(argv[4]),cap=atoi(argv[5]);string out=argv[6];
 auto a=orbit(1250);
 auto neg=quickneg(3,80);
 vector<DFA> filter(1);
 for(int t=1;t<=kfilter;t++)filter.push_back(safe_prefix(t));
 for(int k=1;k<=maxk;k++)for(int mode=0;mode<10;mode++){
   if(mode==9)continue; // Same partition as 1.
   DFA g=History{p,k,mode}.fit(a,0,T);
   for(int j=0;j<=kfilter;j++){
     cout<<T<<" "<<p<<" "<<k<<" "<<mode<<" "<<j<<" "<<g.table.size()<<" ";
     try{
        auto d=j?meet(g,filter[j],cap):g;
        // No minimization. Every individual end slot in the original product is free.
        for(int i=0;i<=T;i++)assert(d.accept(a[i]));
        int matched=0;while(matched<int(a.size())&&d.accept(a[matched]))matched++;
        auto r=solve_terminals(d,a,neg,a.size(),cap);
        cout<<d.table.size()<<" "<<matched<<" ";
        if(r.t>=0){prove(d,r,a);r.dump(cout);}
        else{
           auto dst=out+"-"+to_string(k)+"-"+to_string(mode)+"-"+to_string(j);
           if(r.t==-1){
              assert(d.accept("hK")&&unsafe(d,1).empty());
              ofstream f(dst+".candidate");d.dump(f);cerr<<"RECHECK "<<dst<<endl;
           }
           r.dump(cout);
        }
     }catch(const runtime_error&e){cout<<"LIMIT "<<e.what()<<'\n';}
     cout<<flush;
   }
 }
}

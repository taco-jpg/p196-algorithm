#include "automata.hpp"
#include "terminals.hpp"
int main(int argc,char **argv){
 if(argc!=2)return 2;
 ifstream f(argv[1]);DFA six;
 if(!read_table(f,six)||six.table.size()!=740849)return 3;
 DFA base=safe_base();auto a=orbit(1250);auto neg=quickneg(4,45);
 auto pre=preimage(six,14000000);
 cout<<"preimage "<<pre.table.size()<<endl;
 auto u=meet(base,pre,14000000);pre=DFA{};
 cout<<"raw "<<u.table.size()<<endl;
 auto original=u.masks;auto pu=solve_terminals(u,a,neg,a.size(),1600000);
 if(pu.t>=0)prove(u,pu,a);
 cout<<"raw assignment ";pu.dump(cout);cout<<flush;
 if(pu.t==-1){ofstream z("raw.candidate");u.dump(z);}
 u.masks.swap(original);
 auto d=minimize(u);u=DFA{};
 cout<<"minimized "<<d.table.size()<<endl;
 mt19937 rng(717);for(int t=0;t<50000;t++){
   W w(rng()%150,'a');for(char&c:w)c+=rng()%19;
   w+=65+rng()%11;
   if(valid(w))assert(d.accept(w)==(eventually(w,6)<0));
 }
 cout<<"arithmetic probes 50000; seed "<<d.accept("hK")<<endl;
 auto r=check(d,1,75,100000);
 if(!r.cs.empty())cout<<"closure failure "<<r.cs.front().in<<" "<<r.cs.front().out<<endl;
 auto pf=solve_terminals(d,a,neg,a.size(),2200000);
 if(pf.t>=0)prove(d,pf,a);
 cout<<"minimized assignment ";pf.dump(cout);cout<<flush;
 if(pf.t==-1){ofstream z("min.candidate");d.dump(z);}
}

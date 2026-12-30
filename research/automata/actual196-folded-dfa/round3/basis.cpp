// Store each learned transition array before intersecting with the common
// filter. Re-expansion recovers the exact ASCII arrays on which we tested.
#include "learner.hpp"
#include "terminals.hpp"
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int k=atoi(argv[2]);auto s=safe_prefix(k);
 ifstream src(argv[3]);ofstream dst(argv[4]);if(!src||!dst)return 3;
 if(string(argv[1])=="unpack"){
   DFA d;while(read_table(src,d))minimize(meet(d,s)).dump(dst);
   return 0;
 }
 if(string(argv[1])!="encode"||(k!=2&&k!=3))return 4;
 mt19937 rng(k==2?6307:60617);Sample samples;auto a=orbit(1200);
 samples.pos.insert(a.begin(),a.begin()+(k==2?290:193));
 string line;int expected=0;
 while(getline(src,line)){
    istringstream words(line);int r;words>>r;assert(r==expected++);
    auto tree=samples.build();auto d=tree.make(rng,r%4);d.dump(dst);
    string tok;
    while(words>>tok){
       if(tok.front()=='+'){
         samples.pos.insert(a.begin(),a.begin()+stoi(tok.substr(1))+1);
         continue;
       }
       auto pos=tok.find(':'),right=tok.rfind(':');
       string p=tok.substr(0,pos);
       if(pos==right||stoi(tok.substr(right+1))>=0)samples.neg.insert(p);
       else samples.impl.emplace(p,tok.substr(pos+1,right-pos-1));
    }
 }
 assert(expected==(k==2?195:64));
 return 0;
}

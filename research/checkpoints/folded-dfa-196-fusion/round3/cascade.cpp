#include "cofinal.hpp"
#include "pump.hpp"
#include "fragment.hpp"
// Clipped, order-sensitive counters. Preimage cascades make the state depend
// on the carries and digit patterns of a future word as well as this one.
DFA ramp(int mode,int k) {
    DFA d;d.table.resize(k+1);
    for(int i=0;i<=k;i++){
       d.masks.push_back(1<<((i*3+i/11)%11));
       for(int x=0;x<19;x++){
         int s=0;
         switch(mode){
           case 0:s=(x>=10)-(x<9);break;
           case 1:s=2*(x>=10)-1;break;
           case 2:s=x-9;break;
           case 3:s=(x>=14)-(x<5);break;
           case 4:s=2*(x%2)-1;break;
           case 5:s=(x==18)-(x==0);break;
           case 6:s=(x==9)-(x==11);break;
           case 7:s=(x>8)-(x<8);break;
           case 8:s=(x>=10)?(i/2-i):1;break;
           case 9:s= x==9?0:(x>=10?(k-i+1)/2:-((i+1)/2));break;
           case 10:s=(x%10==9)?-i:(x>9?1:0);break;
           case 11:s=(x%2)?k-i:-(i?1:0);break;
         }
         d.table[i][x]=clamp(i+s,0,k);
       }
    }
    return d;
}
int main(int argc,char**argv) {
 if(argc!=5)return 2;
 int depth=atoi(argv[1]),cap=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]);
 auto a=orbit(1250);auto sn=quickneg(3,64);
 auto base=safe_prefix(depth);
 for(int m=lo;m<hi;m++)for(int size:{2,5,10,19}){
    auto feature=ramp(m,size);auto series=feature;
    for(int t=0;t<=3;t++){
       cout<<depth<<' '<<m<<' '<<size<<' '<<t<<' ';
       try {
          if(t){feature=minimize(preimage(feature,cap));series=meet(series,feature,cap);}
          auto d=meet(base,series,cap);
          cout<<d.table.size()<<' ';
          Proof p=solve_terminals(d,a,sn,a.size(),cap);
          if(p.t>=0)prove(d,p,a);
          if(p.t==-1){
             assert(d.accept("hK")&&unsafe(d,1).empty());
             string tag=to_string(depth)+"-"+to_string(m)+"-"+to_string(size)+"-"+to_string(t);
             ofstream hit("candidate-"+tag);d.dump(hit);cerr<<"POTENTIAL "<<tag<<endl;
          }
          Tail k(d);int rr;
          {Completion c(d,k);rr=c.saturate(k,32,83832);}
          int mid=k.count();
          if(mid&&k.n<=39000){Pump pump(d);pump.sample(k,1,1200000,5509);}
          if(k.count()&&k.n<=18000)partial(k,d,2,83021,1200000);
          if(k.count()&&k.n<=240)k.exact(d);
          cout<<rr<<' '<<mid<<' '<<k.count()<<' ';p.dump(cout);
       }catch(const runtime_error&e){cout<<"LIMIT "<<e.what()<<endl;break;}
       cout<<flush;
    }
 }
}

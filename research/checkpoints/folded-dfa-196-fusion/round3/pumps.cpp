#include "core.hpp"
int main(){
 auto a=orbit(155);
 for(int x=0;x<19;x++) {
   int hits=0;
   for(int t=0;t<int(a.size());t++) for(int i=!x;i<int(a[t].size());i++) {
     string p=a[t].substr(0,i),s=a[t].substr(i);
     int r=eventually(p+W(64,97+x)+s,28);
     if(r<0)continue;
     int thresh=0;
     for(int n=1;n<64;n++)if(eventually(p+W(n,97+x)+s,r)!=r)thresh=n;
     int cost=5*t+4*r+(thresh+1);
     cout<<x<<' '<<cost<<' '<<t<<' '<<i<<' '<<a[t]<<' '<<r<<' '<<thresh+1<<'\n';hits++;
   }
   cerr<<x<<" "<<hits<<'\n';
 }
}

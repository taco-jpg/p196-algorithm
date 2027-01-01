#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
using I=std::int64_t;
I pow10(int m){I p=1;while(m--)p*=10;return p;}
I rev(I a,int m){I r=0;while(m--){r=10*r+a%10;a/=10;}return r;}
bool eleven_power(I a){if(a<=0||a%11)return false;a/=11;while(a%10==0)a/=10;return a==1;}
int main(){
 for(auto [m,k]:std::vector<std::pair<int,int>>{{4,1},{5,1},{6,2}}){
  I B=pow10(m),W=pow10(k),M=pow10(m-2*k);std::vector<I> R(B);
  for(I a=0;a<B;a++)R[a]=rev(a,m);
  I cases=0,ordinary=0,wrapped=0;
  for(I a=0;a<B;a++)for(I e=1;e<W&&a+e<B;e++){
   I c=a+e,r=R[c]-R[a];++cases;
   if(std::abs(r)>=W&&std::abs(r+B)>=W&&std::abs(r-B)>=W)continue;
   assert((a/W)%M==M-1&&(c/W)%M==0);
   if(std::abs(r)<W){assert(eleven_power(e)&&eleven_power(r));++ordinary;}
   else {assert(e==1&&eleven_power(r+B)&&r+B<W);++wrapped;}
  }
  std::cout<<"m="<<m<<" k="<<k<<" pairs="<<cases<<" ordinary="<<ordinary<<" wrapped="<<wrapped<<"\n";
 }
}

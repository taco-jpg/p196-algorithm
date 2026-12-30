#include "cofinal.hpp"
#include "fragment.hpp"
#include "pump.hpp"
// Prefix feature computations. The final 11-bit mask is deliberately left free.
struct Feature {
 int mode,m,t;
 int states()const{
   if(mode==0||mode==1||mode==6||mode==8)return m;
   if(mode==3||mode==4||mode==7)return 2*m;
   if(mode==2)return 4*m;
   if(mode==5)return 1+t*(t+1)/2;
   return m;
 }
 int step(int s,int x)const{
   int r=s%m,v=s/m;
   switch(mode){
    case 0:return (r+(x>=t))%m;
    case 1:return (r+(1)*(x%2==t))%m;
    case 2:{int z=x<9?0:x==9?1:x==10?2:3;return z*m+(r+t*v+z)%m;}
    case 3:{int c=(x+v)/10;return c*m+(r+(t==0?c:t==1?(v!=c):(v&&c)))%m;}
    case 4:{int c=(x>=t);return c*m+(c?(r+1)%m:r)%m;}
    case 5:{
        // Base-19 partition at width t. State 0 is empty.
        int a=(x*t)/19;if(!s)return 1+a*(a+1)/2+a;
        int h=0;while((h+1)*(h+2)/2<s)h++;
        int l=s-1-h*(h+1)/2;int k=max(a,h);return 1+k*(k+1)/2+min(l,a);
    }
    case 6:return (10*r+x)%m;
    case 7:{int h=(x>=t);return h*m+(r+(h!=v))%m;}
    case 8:return (r+(x==t))%m;
   }return 0;
 }
 DFA build()const{
   DFA d;d.table.resize(states());d.masks.resize(states());
   for(int s=0;s<states();s++)for(int x=0;x<19;x++){
       int j=step(s,x);assert(0<=j&&j<states());d.table[s][x]=j;
   }return d;
 }
};

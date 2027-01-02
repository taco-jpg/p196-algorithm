#include <cstdio>
#include <random>
#include <cassert>
using I=long long;
I rv(I x,int p){I r=0;while(p--){r=r*10+x%10;x/=10;}return r;}
int main(){std::mt19937_64 rng(20270101);int s[9]={-1,1,-1,-1,-1,1,-1,1,-1};int g[8]={1,0,0,1,0,0,0,0};for(int k=1;k<=2;k++){int p0=3+2*k;I d0=1;for(int j=0;j<p0;j++)d0*=10;for(int orient:{-1,1}){I n=20000000,pass[24]={};int best=0;for(I i=0;i<n;i++){I x0=d0/10+rng()%(d0-d0/10),y0=rng()%d0;int e0=s[0]*orient>0;if(e0&&y0==0)continue;I x=x0,y=y0,d=d0;int pp=p0,e=e0;int t;for(t=0;t<24;t++){int j=t%8;I c1=y+rv(x,pp)-d;int e1=c1<0;if(e1!=(s[j+1]*orient>0))break;I x1=x+rv(y,pp)+e1;int gg=x1>=d;if(gg!=g[j])break;I d1=d*(gg?10:1),y1=c1+e1*d1;if(x1<d1/10||x1>=d1||y1<0||y1>=d1||(e1&&y1==0))break;x=x1;y=y1;d=d1;pp+=gg;e=e1;pass[t]++;}if(t>best){best=t;if(t>=16)printf("WITNESS k=%d orient=%d T=%d A=%lld C=%lld Aend=%lld Cend=%lld\n",k,orient,t,x0+1-e0,y0-e0*d0,x+1-e,y-e*d);}}
printf("k=%d orient=%d trials=%lld best=%d pass=",k,orient,n,best);for(auto a:pass)printf("%lld,",a);puts("");fflush(stdout);}}}

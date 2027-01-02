// g++ -O3 -std=c++17 precision-seven-focus.cpp -o focus
// ./focus < precision-seven-roots.txt
#include <cstdio>
#include <vector>
#include <utility>
#include <random>
using I=long long;
I rev(I x,I d){I r=0;for(I k=1;k<d;k*=10){r=10*r+x%10;x/=10;}return r;}
const int g[12]={0,1,0,0,1,0,0,0,1,1,0,0};
const int flip[12]={1,0,1,0,1,1,1,0,1,1,1,1};
int main(){std::vector<std::pair<I,I>> roots;I a,b;while(scanf("%lld%lld",&a,&b)==2)roots.emplace_back(a,b);std::mt19937_64 rng(196);for(I mult:{1LL,100LL,10000LL}){I d=10000000*mult, trials=mult<=100?2*roots.size()*mult*mult:20000000,valid=0,best=0,bx=0,by=0,be=0,ct[25]={};for(I i=0;i<trials;i++){I X,Y,e,j;if(mult<=100){e=i%2;j=i/2;auto [a,b]=roots[j/(mult*mult)];X=b*mult+j%mult;Y=a+10000000*((j/mult)%mult);}else{e=rng()%2;auto [a,b]=roots[rng()%roots.size()];X=b*mult+rng()%mult;Y=a+10000000*(rng()%mult);}if((X+1-e+Y-e*d)%11!=0||(e&&Y==0))continue;++valid;I x=X,y=Y,dd=d,ee=e;int t=0;for(;t<24;t++){I C=y+rev(x,dd)-dd,ne=C<0;if(ne!=(ee^flip[t%12]))break;I nx=x+rev(y,dd)+ne;int ng=nx>=dd;if(ng!=g[t%12])break;if(ng&&dd>100000000000000000LL)break;I nd=dd*(ng?10:1),ny=C+ne*nd;if(nx<nd/10||nx>=nd||ny<0||ny>=nd)break;x=nx;y=ny;dd=nd;ee=ne;}ct[t]++;if(t>best){best=t;bx=X;by=Y;be=e;}}printf("d=%lld trials=%lld valid=%lld best=%lld X=%lld Y=%lld e=%lld\n",d,trials,valid,best,bx,by,be);for(int t=0;t<=best;t++)printf("%d:%lld ",t,ct[t]);puts("");}}

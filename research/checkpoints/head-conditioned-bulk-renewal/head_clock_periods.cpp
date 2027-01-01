#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
static int power19(int p){int n=1;while(p--)n*=19;return n;}
static int encode(const int*q,int p){int n=0;for(int i=p-1;i>=0;--i)n=n*19+q[i];return n;}
static void decode(int n,int*q,int p){for(int i=0;i<p;i++){q[i]=n%19;n/=19;}}
static bool safe(const int*q,int p){bool high=false,other=false;for(int i=0;i<p;i++){high|=q[i]>9;other|=q[i]!=0&&q[i]!=11;}return high&&other;}
static void images(const int*q,int p,int&f,int&g){int L[9],H[9],F[9],G[9],k=0;while(q[k]==9)k++;int c=q[k]>9;for(int j=1;j<=p;j++){int i=(k+j)%p;int s=q[i]+c;L[i]=s%10;c=s/10;}c=q[k]>9;for(int j=1;j<=p;j++){int i=(k+p-j)%p;int s=q[i]+c;H[i]=s%10;c=s/10;}for(int i=0;i<p;i++){F[i]=L[i]+H[i];G[i]=L[i]+H[(i+p-1)%p];}f=encode(F,p);g=encode(G,p);}
static bool canonical(const int*q,int p){for(int j=1;j<p;j++)for(int i=0;i<p;i++){int a=q[i],b=q[(i+j)%p];if(a<b)break;if(a>b)return false;}return true;}
static int primitive(const int*q,int p){for(int j=1;j<=p;j++)if(p%j==0){bool ok=true;for(int i=j;i<p;i++)if(q[i]!=q[i%j])ok=false;if(ok)return j;}return p;}
int main(int argc,char**argv){int p=stoi(argv[1]);assert(p>=1&&p<=6);int n=power19(p);constexpr unsigned all=(1<<18)-1;vector<unsigned>fok(all+1),gok(all+1);for(unsigned mask=0;mask<=all;mask++){unsigned f=all,g=all;for(int a=1;a<=18;a++)for(int b=0;b<2;b++){int grow=(a+b>=10);int out=grow?a+1-10*(a/10):2*a+b;if(!(mask&(1u<<(out-1)))){if(grow)g&=~(1u<<(a-1));else f&=~(1u<<(a-1));}}fok[mask]=f;gok[mask]=g;}
vector<unsigned>live(n);int q[9];long count=0;for(int k=0;k<n;k++){decode(k,q,p);if(safe(q,p)){live[k]=all;count+=18;}}cerr<<"p="<<p<<" initial="<<count<<'\n';int round=0;for(;;){long removed=0;for(int k=0;k<n;k++)if(live[k]){decode(k,q,p);int f,g;images(q,p,f,g);unsigned a=live[k],b=a&fok[live[f]]&gok[live[g]];removed+=__builtin_popcount(a^b);live[k]=b;}count-=removed;cerr<<"round="<<++round<<" removed="<<removed<<" remaining="<<count<<'\n';if(!removed)break;}long byPeriod[9]={};for(int k=0;k<n;k++)if(live[k]){decode(k,q,p);if(canonical(q,p)){byPeriod[primitive(q,p)]++;cout<<primitive(q,p);for(int i=0;i<p;i++)cout<<' '<<q[i];cout<<' '<<live[k]<<'\n';}}cerr<<"canonical by primitive period:";for(int i=1;i<=p;i++)cerr<<' '<<i<<':'<<byPeriod[i];cerr<<'\n';}

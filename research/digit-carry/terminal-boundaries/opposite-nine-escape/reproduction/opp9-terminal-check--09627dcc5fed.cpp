// Exact finite terminal escape check for the fixed p11/p12 Opp9 ports.
// Build: g++ -std=c++17 -O3 opp9_terminal_check.cpp -o /tmp/opp9
// Run: /tmp/opp9 ; /tmp/opp9 --independent (symmetric digit normalization)
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
struct Wire { const char *name, *G, *E; int D, K, limit; };
const Wire wires[]={{"p11","00001110001","00111010011",11,5,28},
                    {"p12","100010001000","100101011010",12,6,31}};
struct W { int t,n,c; array<int,16> q; }; // c=-1 even; otherwise doubled central digit
void strip(W &w,const Wire &p){
  int k=0;while(k<w.n&&w.q[k]==9)++k;
  for(int i=k;i<w.n;i++)w.q[i-k]=w.q[i];w.n-=k;
  w.t=(w.t+1)%p.D;
}
// First implementation: original folded two-pass carry equations and Terminal.
bool folded(W &w,const Wire &p){
  int e=p.E[w.t]-'0', a=e, b, A[16], B[16];
  assert(!w.n || w.q[0]!=9);
  for(int i=0;i<w.n;i++){int v=w.q[i]+a; A[i]=v%10; a=v/10;}
  b=w.c<0?a:(w.c+a)/10;
  for(int i=w.n-1;i>=0;i--){int v=w.q[i]+b; B[i]=v%10; b=v/10;}
  if(b!=1-e)return false;
  int d=9*e;
  if(p.G[w.t]=='1'){
    for(int i=0;i<w.n;i++){w.q[i]=A[i]+d;d=B[i];}
    if(w.c>=0){assert(w.n<16);w.q[w.n++]=(w.c+a)%10+d;w.c=-1;}
    else w.c=2*d;
  }else{
    for(int i=0;i<w.n;i++)w.q[i]=A[i]+B[i];
    if(w.c>=0)w.c=2*((w.c+a)%10);
  }
  strip(w,p);return true;
}
// Independent implementation: normalize the *entire* symmetric inner coefficient
// word from low to high with the exact inlet/outlet, then refold its actual digits.
bool direct(W &w,const Wire &p){
  int e=p.E[w.t]-'0', carry=e, n=w.n, odd=(w.c>=0), m=2*n+odd;
  assert(m<32); int digits[33];
  for(int j=0;j<m;j++){
    int q=j<n?w.q[j]:(odd&&j==n?w.c:w.q[m-1-j]);
    int v=q+carry;digits[j]=v%10;carry=v/10;
  }
  if(carry!=1-e)return false;
  if(p.G[w.t]=='1')digits[m++]=9*e;
  w.n=m/2;w.c=m%2?2*digits[m/2]:-1;
  for(int j=0;j<w.n;j++)w.q[j]=digits[j]+digits[m-1-j];
  strip(w,p);return true;
}
int main(int argc,char **argv){
  bool independent=argc==2&&string(argv[1])=="--independent";

  const int expected[2][6]={{9,15,20,24,27,-1},{9,15,19,24,29,30}};
  for(int pi=0;pi<2;pi++){
    const Wire &p=wires[pi];
    for(int n=0;n<p.K;n++){
      uint64_t total=0,valid=0,hist[32]={},bound=1;
      for(int i=0;i<n;i++)bound*=19;
      int maxrun=0,maxn=0;
      for(int t=0;t<(int)p.D;t++)for(uint64_t k=0;k<bound;k++){
        W start{t,n,-1,{}};uint64_t z=k;
        for(int i=0;i<n;i++){start.q[i]=z%19;z/=19;}
        // A non-nine first pair has uniquely forced outward high carry.
        if(n && (p.E[t]=='1'?start.q[0]>=9:start.q[0]<=9))continue;
        for(int c=-1;c<=18;c+=(c==-1?1:2)){
          start.c=c;W w=start;++total;int j=0;
          for(;j<p.limit;j++){if(!(independent?direct(w,p):folded(w,p)))break;maxn=max(maxn,w.n);}
          if(j)++valid;++hist[j];maxrun=max(maxrun,j);
          assert(j<p.limit); // every start fails, not merely a bounded trajectory census
        }
      }
      uint64_t count=n?uint64_t(p.D)*9*(bound/19)*11:uint64_t(p.D)*11;
      assert(total==count&&maxrun==expected[pi][n]);
      cout<<p.name<<" n="<<n<<" total="<<total<<" valid="<<valid<<" maxrun="<<maxrun<<" maxn="<<maxn<<"\n";
      for(int j=0;j<=p.limit;j++)if(hist[j])cout<<j<<":"<<hist[j]<<" ";cout<<endl;
    }
  }
}

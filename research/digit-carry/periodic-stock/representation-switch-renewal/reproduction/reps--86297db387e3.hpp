#include <fstream>
#define main quotient_main
#include "../variable-stock-tagged-contact-20270101/scout.cpp"
#undef main
#include <numeric>
struct Stock{int l,r,p;};
struct Rep{Row raw,base;vector<Stock>s;vector<long long>x;W key;};
// Maximal full tiles at each left-to-right cut; prefer largest removable length.
// Interval-DP representation: optimize globally rather than choose the first maximal run.
int policy=0;
Rep encodeP(Row r,int P,int K){
 Rep a;a.raw=r;a.base.c=r.c;int N=r.q.size();
 vector<long long>val(N+1);vector<int>ps(N),rs(N);
 for(int i=N-1;i>=0;--i){val[i]=val[i+1];rs[i]=i+1;
  for(int p=1;p<=P&&i+K*p<=N;p++){
   if(r.q[i]!=r.q[i+p])continue; int j=i+p;while(j<N&&r.q[j]==r.q[j-p])++j;
   int n=(j-i)/p;if(n<K)continue;
   for(int k=K;k<=n;k++){
    int end=i+k*p; long long gain=(k-K)*p;
    long long score=0;
    switch(policy){
     case 0: score=1000*gain+1;break;
     case 1: score=1000*gain+10*p;break;
     case 2: score=1000*gain+100*(k>=K+1)+p;break;
     case 3: score=1000*gain+100*(p==1)+1;break;
     case 4: score=1000*gain+50*p+1;break;
     default: score=1000*gain+10*(k>=K+1)+1;
    }
    if(val[end]+score>val[i]){val[i]=val[end]+score;ps[i]=p;rs[i]=end;}
   }
  }
 }
 for(int i=0;i<N;){int p=ps[i],end=rs[i];if(!p){a.base.q+=r.q[i++];continue;}
  int l=a.base.q.size();a.base.q+=r.q.substr(i,K*p);a.s.push_back({i,end,p});a.x.push_back((end-i)/p-K);a.key+=to_string(l)+":"+to_string(p)+",";i=end;
 }
 a.key=key(a.base)+"|"+a.key;return a;
}
Row expandP(const Rep&a,const vector<long long>&v){assert(v.size()==a.s.size());Row r;r.c=a.raw.c;int i=0;for(int z=0;z<(int)a.s.size();z++){auto s=a.s[z];r.q+=a.raw.q.substr(i,s.l-i);long long n=(s.r-s.l)/s.p+v[z];assert(n>=3&&n*s.p<1000000);auto w=a.raw.q.substr(s.l,s.p);while(n--)r.q+=w;i=s.r;}r.q+=a.raw.q.substr(i);return r;}

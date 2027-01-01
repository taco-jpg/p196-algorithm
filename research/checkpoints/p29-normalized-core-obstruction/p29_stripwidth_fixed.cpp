#include<bits/stdc++.h>
using namespace std;
int G[11]={0,0,0,1,1,1,0,0,0,0,0}; // override below
int g[11]={0,0,0,0,1,1,1,0,0,0,1},l[11]={0,0,1,1,1,0,1,0,0,1,1};
struct Tr{int len=-1,code=0,w=0;};
int main(int argc,char**argv){int r=atoi(argv[1]),H=argc>2?atoi(argv[2]):200;vector<int>pw(r+1,1);for(int i=1;i<=r;i++)pw[i]=pw[i-1]*19;int N=9*pw[r-1],full=pw[r];cerr<<"depth "<<r<<" states/phase "<<N<<" total "<<11ll*N<<"\n";if(11ll*N>50000000)return 0;
 vector<array<Tr,2>>T(11ll*N);for(int t=0;t<11;t++)for(int code=0;code<N;code++){int a[10],A[10],B[10],x=code;for(int i=r;i--;){a[i]=x%19;x/=19;} // high first digit 0..8
 int low=1;for(int i=0;i<r;i++){B[i]=(a[i]+low)%10;low=(a[i]+low)/10;}
 for(int h0=0;h0<2;h0++){int h=h0;for(int i=r;i--;){A[i]=(a[i]+h)%10;h=(a[i]+h)/10;}if(h)continue;int b[10];bool C=l[t]!=l[(t+1)%11];if(g[t]){b[0]=9-B[0];for(int i=1;i<r;i++)b[i]=18-A[i-1]-B[i];}else for(int i=0;i<r;i++)b[i]=C?18-A[i]-B[i]:A[i]+B[i];int j=0;if(b[0]>9)continue;while(j<r&&b[j]==9)j++;if(j<r&&b[j]>8)continue;int c=0;for(int i=j;i<r;i++)c=c*19+b[i];T[(long long)t*N+code][h0]={r-j,c,g[t]-2*j};}}
 // DP phase offset0, all possible strips at t=0. To handle arbitrary initial phase, use windows ending after complete periods or rotate.
 vector<int>D(N,0),V(N),buf;vector<vector<int>>p(r+1);for(int k=0;k<=r;k++)p[k].resize(k==0?1:9*pw[k-1]);
 vector<int>prev;int maxNo=0;for(int t=0;t<H;t++){for(int k=0;k<=r;k++)fill(p[k].begin(),p[k].end(),-100000000);for(int i=0;i<N;i++)if(D[i]>-100000000)for(auto e:T[(long long)(t%11)*N+i])if(e.len>=0){p[e.len][e.code]=max(p[e.len][e.code],D[i]+e.w);}for(int k=1;k<=r;k++)for(int i=0;i<(int)p[k].size();i++)p[k][i]=max(p[k][i],p[k-1][k==1?0:i/19]);D.swap(p[r]);int mx=*max_element(D.begin(),D.end());if((t+1)%11==0){if(D==prev){cerr<<"FIXED at "<<t+1<<" max "<<mx<<"\n";return 0;}prev=D;}if((t+1)%11==0||t==H-1)cerr<<"t "<<t+1<<" max "<<mx<<" avg "<<double(mx)/(t+1)<<"\n";}
}

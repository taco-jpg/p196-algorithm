// exhaustive survival statistics for width w: counts of Q in [0,18]^w surviving k guard steps (k=1..76)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include "phases.h"
static int W;
// one step: returns false if guards fail; writes next into Z
static inline bool step(int t, const int* Q, int* Z){
    const Ph& P = PH[t];
    int n=W;
    int f[32], r[33];
    f[0]=P.lin;
    int d[32], e[32];
    for(int j=0;j<n;j++){ int s=Q[j]+f[j]; d[j]=s%10; f[j+1]=s/10; }
    r[n]=P.hin;
    for(int j=n-1;j>=0;j--){ int s=Q[j]+r[j+1]; e[j]=s%10; r[j]=s/10; }
    int lo=f[n], hi=r[0];
    if(!((P.okLo>>lo)&1)) return false;
    if(!((P.okHi>>hi)&1)) return false;
    int w[34];
    for(int k=0;k<=n;k++){
        int a = (k<n)? d[k] : P.LH[lo];
        int b;
        if(P.g==1){ b = (k==0)? P.HL[hi] : e[k-1]; }
        else { b = (k<n)? e[k] : P.HR[lo]; }
        w[k]=a+b;
    }
    if(P.m==1){ if(w[0]!=P.tL) return false; }
    else { if(w[n]!=P.tR) return false; }
    for(int j=0;j<n;j++) Z[j]=w[P.m+j];
    return true;
}
int main(int argc,char**argv){
    W=atoi(argv[1]);
    long long total=1; for(int i=0;i<W;i++) total*=19;
    std::vector<long long> cnt(78,0);
    long long closed=0; int shown=0;
    int Q[32], A[32], B[32];
    for(long long x=0;x<total;x++){
        long long y=x; for(int j=0;j<W;j++){ Q[j]=y%19; y/=19; }
        memcpy(A,Q,sizeof(int)*W);
        int t=0;
        for(;t<76;t++){
            if(!step(t,A,B)) break;
            memcpy(A,B,sizeof(int)*W);
        }
        cnt[t]++;
        if(t==76 && memcmp(A,Q,sizeof(int)*W)==0){ closed++; if(shown<5){ shown++; printf("CLOSED:"); for(int j=0;j<W;j++) printf(" %d",Q[j]); printf("\n"); } }
    }
    // survivors >=k
    long long s=0; std::vector<long long> ge(78,0);
    for(int k=76;k>=0;k--){ s+=cnt[k]; ge[k]=s; }
    printf("W=%d total=%lld closed=%lld\n",W,total,closed);
    for(int k=0;k<=76;k++){ if(ge[k]>0) printf("%d:%lld ",k,ge[k]); }
    printf("\n");
}

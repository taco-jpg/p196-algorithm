// Brute-force study of the robust-exterior safety game (same step() as chain_hunt_2026-11-11/kernel.cpp), K <= 6.
// Prints per K: states with a fatal edge, states removed by the safety fixpoint (dead), the safe count, the maximum
// rank (rank = fewest steps in which an adversarial interior can force a state onto a fatal edge), and the cycle
// statistics of the delta = 0 and delta = 1 maps. Cross-check for per.cpp: the F_0 periodic-point counts and the
// maximum rank over F_0-periodic points must equal per.cpp's "periodic points" and "max BFS depth".
// build: g++ -O2 -o game game.cpp        usage: ./game K        (needs about 8 bytes x 19^K of memory)
#include <bits/stdc++.h>
using namespace std;
int K; uint64_t N;
static inline void step(const int* s, int delta, bool& bad, uint64_t& nxt) {
    int d[16], c[16], a[16], b[16];
    d[K - 1] = delta; for (int i = K - 1; i >= 1; i--) d[i - 1] = (s[i] + d[i] >= 10) ? 1 : 0; int g = (s[0] + d[0] >= 10) ? 1 : 0;
    c[0] = 0; for (int i = 0; i + 1 < K; i++) c[i + 1] = (s[i] + c[i] >= 10) ? 1 : 0;
    for (int i = 0; i < K; i++) a[i] = (s[i] + c[i]) % 10;
    if (g == 0) { for (int i = 0; i < K; i++) b[i] = (s[i] + d[i]) % 10; } else { b[0] = 1; for (int i = 0; i + 1 < K; i++) b[i + 1] = (s[i] + d[i]) % 10; }
    bad = true; for (int i = 0; i < K; i++) if (a[i] != b[i]) { bad = false; break; }
    uint64_t x = 0; for (int i = K - 1; i >= 0; i--) x = x * 19 + (a[i] + b[i]); nxt = x;
}
static inline void dec(uint64_t x, int* s){ for(int i=0;i<K;i++){ s[i]=x%19; x/=19; } }
int main(int argc,char**argv){
    K=atoi(argv[1]); N=1; for(int i=0;i<K;i++) N*=19;
    vector<uint32_t> succ(2*N); vector<uint8_t> bade(N,0);
    for(uint64_t x=0;x<N;x++){ int s[16]; dec(x,s); for(int dl=0;dl<2;dl++){ bool bad; uint64_t nx; step(s,dl,bad,nx); succ[2*x+dl]=(uint32_t)nx; if(bad) bade[x]|=(1<<dl);} }
    uint64_t nb=0; for(uint64_t x=0;x<N;x++) if(bade[x]) nb++;
    // rank by BFS-style passes
    vector<uint8_t> rk(N,255); vector<uint32_t> cur;
    for(uint64_t x=0;x<N;x++) if(bade[x]){ rk[x]=0; }
    int t=0; uint64_t dead=nb; vector<uint64_t> hist; hist.push_back(nb);
    while(true){ vector<uint32_t> nw; for(uint64_t x=0;x<N;x++) if(rk[x]==255){ uint32_t a=succ[2*x],b=succ[2*x+1]; if(rk[a]<=t || rk[b]<=t) nw.push_back((uint32_t)x);}
        if(nw.empty()) break; t++; for(uint32_t x:nw) rk[x]=(uint8_t)min(t,254); hist.push_back(nw.size()); dead+=nw.size(); }
    printf("K=%d N=%llu states-with-bad-edge=%llu dead=%llu safe=%llu maxrank=%d\n",K,(unsigned long long)N,(unsigned long long)nb,(unsigned long long)dead,(unsigned long long)(N-dead),t);
    printf(" rank histogram (cum counts by rank):"); for(size_t i=0;i<hist.size();i++) printf(" %zu:%llu",i,(unsigned long long)hist[i]); printf("\n");
    // periodic points of F_0 and F_1
    for(int dl=0;dl<2;dl++){
        vector<uint32_t> stamp(N,0xffffffffu); uint64_t ncyc=0, nper=0; uint64_t maxcyc=0;
        vector<uint8_t> isper(N,0);
        for(uint64_t x0=0;x0<N;x0++){ if(stamp[x0]!=0xffffffffu) continue; uint64_t x=x0; while(stamp[x]==0xffffffffu){ stamp[x]=(uint32_t)x0; x=succ[2*x+dl]; }
            if(stamp[x]==(uint32_t)x0){ // new cycle through x
                uint64_t y=x; uint64_t len=0; do{ isper[y]=1; len++; y=succ[2*y+dl]; }while(y!=x); ncyc++; nper+=len; maxcyc=max(maxcyc,len);} }
        // how many periodic points survive (not dead)?
        uint64_t perSafe=0; for(uint64_t x=0;x<N;x++) if(isper[x] && rk[x]==255) perSafe++;
        // rank stats of periodic points
        int maxr=0; for(uint64_t x=0;x<N;x++) if(isper[x] && rk[x]!=255) maxr=max(maxr,(int)rk[x]);
        printf(" F_%d: cycles=%llu periodic points=%llu maxcyclen=%llu  periodic&safe=%llu  max rank over periodic points=%d\n",dl,(unsigned long long)ncyc,(unsigned long long)nper,(unsigned long long)maxcyc,(unsigned long long)perSafe,maxr);
    }
    return 0;
}

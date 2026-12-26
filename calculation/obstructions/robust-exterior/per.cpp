// Exact emptiness test of the robust-exterior safety game of chain_hunt_2026-11-11/kernel.cpp (same step()).
// Game: state = pair sums of the outer K columns (19^K states); each step an unknown interior adds a carry bit
// delta in {0,1}; an edge is FATAL when the next outer block is palindromic. The SAFE set is the largest set of
// states closed under both deltas with no fatal edge; a nonempty safe set would prove a Lychrel number from the
// outer K digit pairs alone.
// Fact used: a nonempty safe set S is closed under F_0 (the delta = 0 successor map), so it contains an F_0-periodic
// point p, and the forward closure of p under F_0 and F_1 lies in S. Conversely a fatal-edge-free forward closure of
// any p is itself a safe set. So S is nonempty iff some F_0-periodic point has a fatal-edge-free closure.
// Step 1: iterate the image of F_0 on a 19^K-bit set until it is stable; the stable set is exactly the F_0-periodic points.
// Step 2: BFS over both deltas from each periodic point; stop at the first fatal edge. A BFS that ends without one
//         prints "SAFE closed set ..." (never happened for K <= 7).
// build: g++ -O2 -fopenmp -o per per.cpp        usage: ./per K        (progress lines go to stderr)
// K = 7 (893,871,739 states, two 112 MB bitsets) took 9 min 38 s on 2 cores.
#include <bits/stdc++.h>
#include <omp.h>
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
    uint64_t W=(N+63)/64;
    vector<atomic<uint64_t>> A(W), B(W);
    for(uint64_t w=0;w<W;w++){ A[w].store(~0ULL); B[w].store(0);}
    if(N%64) A[W-1].store((1ULL<<(N%64))-1);
    uint64_t cnt=N; int it=0; double t0=omp_get_wtime();
    while(true){
        for(uint64_t w=0;w<W;w++) B[w].store(0,memory_order_relaxed);
        #pragma omp parallel for schedule(dynamic,4096)
        for(uint64_t w=0;w<W;w++){ uint64_t bits=A[w].load(memory_order_relaxed); while(bits){ int j=__builtin_ctzll(bits); bits&=bits-1; uint64_t x=w*64+j; int s[16]; dec(x,s); bool bad; uint64_t nx; step(s,0,bad,nx); B[nx>>6].fetch_or(1ULL<<(nx&63),memory_order_relaxed);} }
        uint64_t c2=0; for(uint64_t w=0;w<W;w++) c2+=__builtin_popcountll(B[w].load());
        it++; fprintf(stderr,"image pass %d: |I|=%llu  (%.0fs)\n",it,(unsigned long long)c2,omp_get_wtime()-t0);
        bool same=(c2==cnt); // image of I is subset of I, equal size => stable
        for(uint64_t w=0;w<W;w++) A[w].store(B[w].load(),memory_order_relaxed);
        if(same) break; cnt=c2; }
    vector<uint64_t> P; for(uint64_t w=0;w<W;w++){ uint64_t bits=A[w].load(); while(bits){ int j=__builtin_ctzll(bits); bits&=bits-1; P.push_back(w*64+j);} }
    printf("K=%d N=%llu F_0 periodic points=%zu\n",K,(unsigned long long)N,P.size()); fflush(stdout);
    // BFS from each periodic point until a bad edge is found
    size_t nsafe=0; uint64_t maxVisited=0; int maxDepth=0; uint64_t totVis=0;
    for(size_t pi=0;pi<P.size();pi++){
        unordered_set<uint64_t> vis; vector<uint64_t> cur{P[pi]}; vis.insert(P[pi]); int depth=0; bool found=false;
        while(!cur.empty() && !found){
            vector<uint64_t> nxtl;
            for(uint64_t x: cur){ int s[16]; dec(x,s); for(int dl=0;dl<2;dl++){ bool bad; uint64_t nx; step(s,dl,bad,nx); if(bad){found=true;break;} if(!vis.count(nx)){ vis.insert(nx); nxtl.push_back(nx);} } if(found) break; }
            if(found) break; cur.swap(nxtl); depth++; }
        totVis+=vis.size(); maxVisited=max<uint64_t>(maxVisited,vis.size()); maxDepth=max(maxDepth,depth);
        if(!found){ nsafe++; printf("SAFE closed set of size %zu from periodic point:",vis.size()); int s[16]; dec(P[pi],s); for(int i=0;i<K;i++) printf(" %d",s[i]); printf("\n"); }
    }
    printf("K=%d: periodic points=%zu  safe (closed, bad-free) = %zu  max BFS depth to first bad edge=%d  max states visited=%llu\n",K,P.size(),nsafe,maxDepth,(unsigned long long)maxVisited);
    return 0; }

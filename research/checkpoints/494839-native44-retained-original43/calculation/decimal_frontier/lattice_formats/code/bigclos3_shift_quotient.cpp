// bigclos3: the rooted-closure BFS of chain_hunt_2026-11-11/bigclos2.cpp with the clock's time-shift symmetry divided out.
// If the overflow clock g satisfies g[(t+s)%P]==g[t], shifting a column history by s steps maps closure edges to closure
// edges, so the BFS keeps one representative per shift-orbit (the lexicographically smallest rotation) and stores about
// 1/|G| of the nodes (|G| = number of such shifts: 8 for (01)^8, 12 for (01)^12, 6 for (0001)^6).
// Output: classes = stored nodes; weighted_* = sums of orbit sizes = the numbers bigclos2 prints (nodes, live, frontier).
// Cyclic components are printed as classes and histories (total orbit size). One quotient component can merge several
// shift-related components of the original graph, so "histories" is NOT the lattice period m. For that reason the m|S test
// and the centre-free fold test are not run here: use bigclos2 on the same clock for them.
// Tool only, no result claimed. Checked (COMPUTED): nodes, maxdepth, live, frontier and cycle totals per kind are identical
// to bigclos2 on 15 small clocks (bases 10, 9, 13; |G| = 1..7; four of them with a non-trivial closure) and on (01)^8, where
//   ./bigclos3 0101010101010101 60000000   gives   weighted_nodes=17282924 complete=1 maxdepth=590 weighted_live=1989  (21 s).
// Not decided with it: (01)^12 and (0001)^6 stop at a cap of 40,000,000 classes (UNDECIDED).
// Memory: about 80 bytes per stored class; CAPCLASSES caps stored classes (not histories) and must stay below 4.29e9.
// Progress goes to stderr every 2^20 expansions.
// Build:  c++ -O2 -std=c++17 -o bigclos3 bigclos3_shift_quotient.cpp      Usage: bigclos3 CLOCK CAPCLASSES [BASE]
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <new>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
static int B = 10;
static int P;
static vector<int> ga;
static vector<uint8_t> Ha, Hb, Hc, Hd, Hs, Hcp, A, Bv, D;
static vector<uint8_t> emitted; static int nem;
static vector<int> Gs;                 // shifts s with g[(t+s)%P]==g[t]
static vector<vector<int>> perm;       // perm[i][k]: byte index of the rotated copy
static int canon(const uint8_t* in, uint8_t* out) {   // writes the smallest rotation to out, returns number of ties (= stabiliser size)
    int best = 0, ties = 1; int n = 2 * P; const vector<int>* pb = &perm[0];
    for (size_t i = 1; i < Gs.size(); i++) {
        const vector<int>& pc = perm[i]; int c = 0;
        for (int k = 0; k < n; k++) { uint8_t x = in[pc[k]], y = in[(*pb)[k]]; if (x != y) { c = x < y ? -1 : 1; break; } }
        if (c < 0) { best = (int)i; pb = &pc; ties = 1; } else if (c == 0) ties++;
    }
    for (int k = 0; k < n; k++) out[k] = in[(*pb)[k]];
    (void)best; return ties;
}
static inline void packn(uint8_t* s, const uint8_t* a, const uint8_t* b, const uint8_t* c, const uint8_t* d) {
    for (int t = 0; t < P; t++) { s[2 * t] = (uint8_t)(a[t] * 16 + b[t]); s[2 * t + 1] = (uint8_t)(c[t] * 4 + d[t]); }
}
static inline void unpackn(const uint8_t* s, uint8_t* a, uint8_t* b, uint8_t* c, uint8_t* d) {
    for (int t = 0; t < P; t++) { uint8_t x = s[2 * t], y = s[2 * t + 1]; a[t] = x >> 4; b[t] = x & 15; c[t] = y >> 2; d[t] = y & 3; }
}
static void dfs(int t) {
    if (t == P) { if (A[P] == A[0] && Bv[P] == Bv[0]) { emitted.resize((size_t)(nem + 1) * 2 * P); packn(&emitted[(size_t)nem * 2 * P], A.data(), Bv.data(), Hcp.data(), D.data()); nem++; } return; }
    int sp = A[t] + Bv[t];
    int dt = Hd[t];
    int dopts[2], nd;
    if (dt != 2) {
        if (sp == B - 1) { dopts[0] = dt; nd = 1; }
        else { if ((sp >= B ? 1 : 0) != dt) return; if (ga[t] == 0) { dopts[0] = 0; dopts[1] = 1; nd = 2; } else { dopts[0] = 2; nd = 1; } }
    } else { if (sp == B - 1) { dopts[0] = 0; dopts[1] = 1; nd = 2; } else { dopts[0] = 2; nd = 1; } }
    for (int k = 0; k < nd; k++) {
        int dp = dopts[k]; D[t] = dp; int nb;
        if (ga[t] == 0) nb = (sp + dp) % B;
        else { int actual; if (dt != 2) actual = dt; else actual = (sp == B - 1) ? dp : (sp >= B ? 1 : 0); nb = (Hs[t] + actual) % B; }
        Bv[t + 1] = nb; A[t + 1] = (sp + Hcp[t]) % B; dfs(t + 1);
    }
}
static void expand(const uint8_t* H) {
    unpackn(H, Ha.data(), Hb.data(), Hc.data(), Hd.data());
    for (int t = 0; t < P; t++) { Hs[t] = Ha[t] + Hb[t]; Hcp[t] = (Hs[t] + Hc[t] >= B) ? 1 : 0; }
    nem = 0;
    bool b0known = (ga[P - 1] == 1 && Hd[P - 1] != 2);
    int b0fix = b0known ? (Hs[P - 1] + Hd[P - 1]) % B : -1;
    for (int a0 = 0; a0 < B; a0++) for (int b0 = 0; b0 < B; b0++) { if (b0known && b0 != b0fix) continue; A[0] = a0; Bv[0] = b0; dfs(0); }
}
static vector<uint8_t> pool; static vector<uint32_t> table; static uint64_t mask; static vector<uint16_t> depth;
static inline uint64_t hashn(const uint8_t* s) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < 2 * P; i++) { h ^= s[i]; h *= 1099511628211ULL; } h ^= h >> 29; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 32; return h; }
static inline uint32_t insert(const uint8_t* s, int dep) {
    uint64_t h = hashn(s) & mask;
    while (true) { uint32_t v = table[h]; if (v == 0xffffffffu) break; if (memcmp(&pool[(size_t)v * 2 * P], s, 2 * P) == 0) return v; h = (h + 1) & mask; }
    uint32_t n = (uint32_t)(pool.size() / (2 * P)); pool.insert(pool.end(), s, s + 2 * P); table[h] = n; depth.push_back((uint16_t)dep); return n;
}
int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s CLOCK CAPCLASSES [BASE]\n", argv[0]); return 2; }
    string s = argv[1]; long long cap = atoll(argv[2]); if (argc > 3) B = atoi(argv[3]); P = s.size(); ga.resize(P); int S = 0; for (int t = 0; t < P; t++) { ga[t] = s[t] - '0'; S += ga[t]; }
    for (int sh = 0; sh < P; sh++) { bool ok = true; for (int t = 0; t < P; t++) if (ga[(t + sh) % P] != ga[t]) { ok = false; break; } if (ok) Gs.push_back(sh); }
    perm.assign(Gs.size(), vector<int>(2 * P)); for (size_t i = 0; i < Gs.size(); i++) for (int k = 0; k < 2 * P; k++) perm[i][k] = 2 * ((k / 2 + Gs[i]) % P) + (k % 2);
    try { pool.reserve((size_t)cap * 2 * P + 4096); depth.reserve((size_t)cap + 1024); } catch (const std::bad_alloc&) { /* no up-front reservation: the vectors grow as needed */ }
    Ha.assign(P, 0); Hb.assign(P, 0); Hc.assign(P, 0); Hd.assign(P, 0); Hs.assign(P, 0); Hcp.assign(P, 0); A.assign(P + 1, 0); Bv.assign(P + 1, 0); D.assign(P, 0);
    uint64_t tsz = 1 << 16; table.assign(tsz, 0xffffffffu); mask = tsz - 1;
    vector<uint8_t> z(P, 0), dg(P), root(2 * P); for (int t = 0; t < P; t++) dg[t] = ga[t];
    packn(root.data(), z.data(), z.data(), z.data(), dg.data());
    vector<uint8_t> cbuf(2 * P);
    expand(root.data()); { vector<uint8_t> em = emitted; int k = nem; for (int e = 0; e < k; e++) { canon(&em[(size_t)e * 2 * P], cbuf.data()); insert(cbuf.data(), 0); } }
    vector<uint32_t> eoff; vector<uint32_t> edst; eoff.push_back(0);
    size_t i = 0; bool complete = true; vector<uint8_t> cur(2 * P), em;
    while (i < pool.size() / (2 * P)) {
        size_t n = pool.size() / (2 * P);
        if (n * 2 > tsz) {   // grow table
            tsz <<= 2; mask = tsz - 1; table.assign(tsz, 0xffffffffu);
            for (size_t v = 0; v < n; v++) { uint64_t h = hashn(&pool[v * 2 * P]) & mask; while (table[h] != 0xffffffffu) h = (h + 1) & mask; table[h] = (uint32_t)v; }
        }
        memcpy(cur.data(), &pool[i * 2 * P], 2 * P); expand(cur.data());
        em.assign(emitted.begin(), emitted.begin() + (size_t)nem * 2 * P); int k = nem;
        for (int e = 0; e < k; e++) { canon(&em[(size_t)e * 2 * P], cbuf.data()); uint32_t w = insert(cbuf.data(), depth[i] + 1); edst.push_back(w); }
        eoff.push_back((uint32_t)edst.size());
        i++;
        if ((i & 0xFFFFF) == 0) fprintf(stderr, "[%.0fs] expanded=%zu classes=%zu depth=%d edges=%zu\n", (double)clock() / CLOCKS_PER_SEC, i, pool.size() / (2 * P), (int)depth[i - 1], edst.size());
        if ((long long)(pool.size() / (2 * P)) > cap) { complete = false; break; }
    }
    size_t n = pool.size() / (2 * P); size_t nexp = i;
    int maxd = 0; for (size_t v = 0; v < n; v++) maxd = max(maxd, (int)depth[v]);
    // liveness: dead = expanded and all successors dead; unexpanded nodes (cap) count as unknown = alive
    vector<uint8_t> dead(n, 0); bool ch = true; int passes = 0;
    while (ch) { ch = false; passes++; for (size_t v = nexp; v-- > 0;) { if (dead[v]) continue; bool all = true; for (uint32_t e = eoff[v]; e < eoff[v + 1]; e++) if (!dead[edst[e]]) { all = false; break; } if (all) { dead[v] = 1; ch = true; } } }
    size_t live = 0, frontier = 0; for (size_t v = 0; v < n; v++) if (!dead[v]) { if (v < nexp) live++; else frontier++; }
    // weighted counts: orbit size = |G| / |stabiliser|
    unsigned long long wn = 0, wlive = 0, wfront = 0;
    for (size_t v = 0; v < n; v++) { const uint8_t* H = &pool[v * 2 * P]; int stab = 0; for (size_t g2 = 0; g2 < Gs.size(); g2++) { bool eq = true; for (int k = 0; k < 2 * P; k++) if (H[perm[g2][k]] != H[k]) { eq = false; break; } if (eq) stab++; }
        unsigned long long w = Gs.size() / stab; wn += w; if (!dead[v]) { if (v < nexp) wlive += w; else wfront += w; } }
    printf("T=%d clock=%s S=%d |G|=%zu classes=%zu weighted_nodes=%llu complete=%d maxdepth=%d live_classes=%zu weighted_live=%llu frontier_classes=%zu weighted_frontier=%llu", P, s.c_str(), S, Gs.size(), n, wn, complete ? 1 : 0, maxd, live, wlive, frontier, wfront);
    // cyclic components among live expanded nodes (Tarjan, iterative)
    if (live > 0) {
        vector<uint32_t> L; for (size_t v = 0; v < nexp; v++) if (!dead[v]) L.push_back((uint32_t)v);
        unordered_map<uint32_t, int> idx; for (size_t k = 0; k < L.size(); k++) idx[L[k]] = (int)k;
        int m = L.size(); vector<vector<int>> ad(m);
        for (int k = 0; k < m; k++) { uint32_t v = L[k]; for (uint32_t e = eoff[v]; e < eoff[v + 1]; e++) { auto it = idx.find(edst[e]); if (it != idx.end()) ad[k].push_back(it->second); } }
        vector<int> index(m, -1), low(m, 0), comp(m, -1); vector<char> onst(m, 0); vector<int> stk; int id2 = 0, ncomp = 0; vector<int> csz;
        for (int r = 0; r < m; r++) { if (index[r] != -1) continue; vector<pair<int, int>> work; work.push_back({r, 0});
            while (!work.empty()) { int v = work.back().first; int pi = work.back().second; if (pi == 0) { index[v] = low[v] = id2++; stk.push_back(v); onst[v] = 1; }
                bool rec = false; while (pi < (int)ad[v].size()) { int w = ad[v][pi++]; if (index[w] == -1) { work.back().second = pi; work.push_back({w, 0}); rec = true; break; } else if (onst[w]) low[v] = min(low[v], index[w]); }
                if (rec) continue; work.pop_back(); if (!work.empty()) { int u = work.back().first; low[u] = min(low[u], low[v]); }
                if (low[v] == index[v]) { int sz = 0; while (true) { int w = stk.back(); stk.pop_back(); onst[w] = 0; comp[w] = ncomp; sz++; if (w == v) break; } csz.push_back(sz); ncomp++; } } }
        vector<char> cyc(ncomp, 0); vector<int> mind(ncomp, INT_MAX), rep(ncomp, -1);
        for (int k = 0; k < m; k++) { if (csz[comp[k]] > 1) cyc[comp[k]] = 1; else for (int w : ad[k]) if (w == k) cyc[comp[k]] = 1; mind[comp[k]] = min(mind[comp[k]], (int)depth[L[k]]); rep[comp[k]] = k; }
        printf(" cycles:");
        // weighted size of each cyclic component = number of original histories it stands for (orbit sizes summed)
        vector<unsigned long long> wsz(ncomp, 0);
        for (int k = 0; k < m; k++) { const uint8_t* H = &pool[(size_t)L[k] * 2 * P]; int stab = 0; for (size_t g2 = 0; g2 < Gs.size(); g2++) { bool eq = true; for (int q = 0; q < 2 * P; q++) if (H[perm[g2][q]] != H[q]) { eq = false; break; } if (eq) stab++; } wsz[comp[k]] += Gs.size() / stab; }
        for (int c = 0; c < ncomp; c++) if (cyc[c]) { const uint8_t* H = &pool[(size_t)L[rep[c]] * 2 * P]; bool wire = true; for (int t = 0; t < P; t++) { uint8_t x = H[2 * t]; if ((x >> 4) + (x & 15) != B - 1) wire = false; }
            printf(" [classes=%d histories=%llu %s depth=%d]", csz[c], wsz[c], wire ? "wire" : (wsz[c] == 1 ? "uniform" : "lattice"), mind[c]); }
        // (centre-free fold test omitted in the quotient run)
    }
    printf("\n");
    return 0;
}

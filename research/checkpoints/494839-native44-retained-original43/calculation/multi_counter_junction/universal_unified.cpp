// UNIFIED ZERO-CAVEAT BULK+FOLD A-SLOWED UNIVERSAL NO-GO PROVER (hat{G}_K^A(W))!
// Theorem (Unified Bulk+Fold Slowed Infimum Front Theorem):
// Let W be a left band (absorbing lattice or neutral wire) on clock g (period T, fold speed v_fold = sum(g)/(2T) < 1).
// Let A in {0, 1}^P (T | P) be ANY periodic mask with rho(A) = sum(A)/P > v_fold.
// Every infinite RAA orbit with eventual clock g and non-shrinking left band W (liminf x(t) > -inf)
// defines psi(t) with r(t) = H(t) - psi(t) >= 0, giving an infinite path in hat{G}_K^A(W)
// (mode=BULK when r(t) >= K, mode=FOLD(L, par, mid) when r(t) = L < K) that visits
// is_front(u) (w[0] != bg[0] OR (FOLD && L == 0)) infinitely often with limsup psi(t)/t <= v_fold!
//
// Exact Homomorphism pi_K : hat{G}_K^A(W) -> hat{G}_{K-1}^A(W):
//   BULK(K, w[0..K-1])      -> BULK(K-1, w[0..K-2])
//   FOLD(K-1, par, w, mid)  -> BULK(K-1, w[0..K-2])
//   FOLD(L < K-1, ...)      -> FOLD(L, ...)
// Every edge of hat{G}_K^A projects to an edge of hat{G}_{K-1}^A with identical weight a and preserves is_front!
// Therefore:
//   - valid_f0 == 0 -> ABSOLUTE ZERO-CAVEAT TOTAL UNIVERSAL NO-GO (NO base-B integer whatsoever!)
//   - valid_growing == 0 -> ABSOLUTE ZERO-CAVEAT GROWTH UNIVERSAL NO-GO (Delta_n <= 0 for ALL base-B integers!)
//
// Compile: g++ -O3 -std=c++17 universal_unified.cpp -o /tmp/universal_unified
#include <bits/stdc++.h>
using namespace std;

struct Band {
    int B, m, T, r9, sumG;
    bool is_wire;
    vector<int> g;
    vector<vector<int>> rows, cs, ds, dls, dhs;
};

static Band build_band(int B, const vector<int>& W, const vector<int>& g, const string& cd_str = "") {
    Band bd;
    bd.B = B; bd.m = W.size(); bd.T = g.size(); bd.g = g;
    bd.sumG = 0; for (int x : g) bd.sumG += x;
    bd.is_wire = !cd_str.empty();
    if (bd.is_wire) {
        assert(bd.m == 1 && W[0] == B - 1);
        bd.r9 = 0;
        bd.rows.assign(bd.T + 1, {B - 1});
        stringstream ss(cd_str); string tok;
        for (int t = 0; t < bd.T; t++) {
            assert(getline(ss, tok, ','));
            int c = tok[0] - '0', d = tok[2] - '0';
            bd.cs.push_back({c}); bd.ds.push_back({d});
            bd.dls.push_back({(B - 1 + c) % B}); bd.dhs.push_back({(B - 1 + d) % B});
        }
        return bd;
    }
    bd.rows.push_back(W); bd.r9 = 0;
    for (int t = 0; t < bd.T; t++) {
        const auto& w = bd.rows.back();
        int run = 0, best = 0;
        for (int k = 0; k < 2 * bd.m; k++) {
            if (w[k % bd.m] == B - 1) { run++; best = max(best, run); } else run = 0;
        }
        assert(best < bd.m);
        bd.r9 = max(bd.r9, best);
        int c = 0;
        for (int rep = 0; rep < 2; rep++) for (int x : w) c = (x + c >= B) ? 1 : 0;
        vector<int> cr(bd.m), dlr(bd.m);
        for (int j = 0; j < bd.m; j++) { cr[j] = c; dlr[j] = (w[j] + c) % B; c = (w[j] + c >= B) ? 1 : 0; }
        int d = 0;
        for (int rep = 0; rep < 2; rep++) for (int j = bd.m - 1; j >= 0; j--) d = (w[j] + d >= B) ? 1 : 0;
        vector<int> dr(bd.m), dhr(bd.m);
        for (int j = bd.m - 1; j >= 0; j--) { dr[j] = d; dhr[j] = (w[j] + d) % B; d = (w[j] + d >= B) ? 1 : 0; }
        vector<int> nxt(bd.m);
        for (int j = 0; j < bd.m; j++) nxt[j] = dlr[j] + dhr[(j - g[t] + bd.m) % bd.m];
        bd.cs.push_back(move(cr)); bd.ds.push_back(move(dr));
        bd.dls.push_back(move(dlr)); bd.dhs.push_back(move(dhr));
        bd.rows.push_back(move(nxt));
    }
    assert(bd.rows[bd.T] == bd.rows[0]);
    return bd;
}

static inline int modp(int a, int m) { int r = a % m; return r < 0 ? r + m : r; }

// Unified state key:
//   is_fold = 0 (BULK): len = K, par = 0, mid = 0, w = K cells packed
//   is_fold = 1 (FOLD): len = L in 0..K-1, par in {0, 1}, mid in 0..B-1 (0 if par==0), w = L cells packed
// Pack metadata into high bits of a struct (uint64_t w; uint16_t meta)
struct UKey {
    uint64_t w;
    uint16_t meta; // (is_fold << 15) | (len << 10) | (par << 9) | mid
    bool operator==(const UKey& o) const { return w == o.w && meta == o.meta; }
};
static inline uint16_t mk_meta(int is_fold, int len, int par, int mid) {
    return (uint16_t)((is_fold << 15) | (len << 10) | (par << 9) | mid);
}
static inline int get_is_fold(uint16_t m) { return (m >> 15) & 1; }
static inline int get_len(uint16_t m) { return (m >> 10) & 31; }
static inline int get_par(uint16_t m) { return (m >> 9) & 1; }
static inline int get_mid(uint16_t m) { return m & 511; }

struct UKeyHash {
    size_t operator()(const UKey& k) const {
        uint64_t x = k.w ^ ((uint64_t)k.meta * 0x9e3779b97f4a7c15ULL);
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return (size_t)(x ^ (x >> 31));
    }
};

static vector<int> tarjan_csr(int n, const vector<uint32_t>& head, const vector<uint32_t>& edges, int& num_sccs) {
    vector<int> idx(n, -1), low(n, 0), comp(n, -1);
    vector<uint8_t> onst(n, 0);
    vector<int> st; st.reserve(n / 4 + 16);
    vector<pair<int, uint32_t>> work; work.reserve(1024);
    int timer = 0; num_sccs = 0;
    for (int r = 0; r < n; r++) {
        if (idx[r] != -1) continue;
        work.push_back({r, head[r]});
        idx[r] = low[r] = timer++; st.push_back(r); onst[r] = 1;
        while (!work.empty()) {
            auto& [u, ei] = work.back();
            if (ei < head[u + 1]) {
                int w = (int)(edges[ei++] >> 1);
                if (idx[w] == -1) {
                    idx[w] = low[w] = timer++; st.push_back(w); onst[w] = 1;
                    work.push_back({w, head[w]});
                } else if (onst[w]) {
                    if (idx[w] < low[u]) low[u] = idx[w];
                }
            } else {
                int v = u; work.pop_back();
                if (!work.empty()) {
                    int p = work.back().first;
                    if (low[v] < low[p]) low[p] = low[v];
                }
                if (low[v] == idx[v]) {
                    int cnt = 0, first_w = -1;
                    while (true) {
                        int w = st.back(); st.pop_back(); onst[w] = 0;
                        comp[w] = num_sccs; cnt++; first_w = w;
                        if (w == v) break;
                    }
                    bool cyc = (cnt > 1);
                    if (!cyc) {
                        for (uint32_t e = head[v]; e < head[v + 1]; e++) {
                            if ((int)(edges[e] >> 1) == v) { cyc = true; break; }
                        }
                    }
                    if (cyc) num_sccs++;
                    else comp[first_w] = -1;
                }
            }
        }
    }
    return comp;
}

static bool has_cycle_mean_le_csr(const vector<int>& scc_nodes, const vector<int>& local_id,
                                  const vector<uint32_t>& head, const vector<uint32_t>& edges,
                                  int cid, const vector<int>& comp,
                                  long long num, long long denom) {
    int n = scc_nodes.size();
    long long mult = (long long)n + 1;
    vector<long long> dist(n, 0);
    vector<int> pred(n, -1), pred_a(n, 0), cnt(n, 0);
    vector<uint8_t> inq(n, 1);
    deque<int> q;
    for (int i = 0; i < n; i++) q.push_back(i);

    auto find_cycle_from = [&](int start) -> bool {
        vector<int> vis(n, -1);
        int cur = start;
        for (int step = 0; step < n + 2 && cur != -1; step++) {
            if (vis[cur] != -1) {
                int x = cur, len = 0;
                long long sum_a = 0;
                do { sum_a += pred_a[x]; x = pred[x]; len++; } while (x != cur && len <= n);
                if (x == cur && denom * sum_a <= num * (long long)len) return true;
                return false;
            }
            vis[cur] = step;
            cur = pred[cur];
        }
        return false;
    };

    long long relax_ops = 0;
    while (!q.empty()) {
        int li = q.front(); q.pop_front(); inq[li] = 0;
        int u = scc_nodes[li];
        for (uint32_t ei = head[u]; ei < head[u + 1]; ei++) {
            int v = (int)(edges[ei] >> 1);
            if (comp[v] != cid) continue;
            int a = (int)(edges[ei] & 1);
            int lj = local_id[v];
            long long w = mult * (denom * (long long)a - num) - 1;
            if (dist[li] + w < dist[lj]) {
                dist[lj] = dist[li] + w;
                pred[lj] = li; pred_a[lj] = a;
                if (++cnt[lj] >= n) { if (find_cycle_from(lj)) return true; }
                if (!inq[lj]) {
                    inq[lj] = 1;
                    if (!q.empty() && dist[lj] < dist[q.front()]) q.push_front(lj);
                    else q.push_back(lj);
                }
                if ((++relax_ops & 65535) == 0) { if (find_cycle_from(lj)) return true; }
            }
        }
    }
    for (int li = 0; li < n; li++) {
        int u = scc_nodes[li];
        for (uint32_t ei = head[u]; ei < head[u + 1]; ei++) {
            int v = (int)(edges[ei] >> 1);
            if (comp[v] != cid) continue;
            int a = (int)(edges[ei] & 1);
            int lj = local_id[v];
            long long w = mult * (denom * (long long)a - num) - 1;
            assert(dist[lj] <= dist[li] + w);
        }
    }
    return false;
}

static void run_unified(const Band& bd, const vector<int>& A, int Kmax, long long cap_states) {
    int B = bd.B, M = 2 * B - 1, m = bd.m, T = bd.T;
    int P = A.size();
    assert(P % T == 0);
    int bits = 0; while ((1 << bits) < M) bits++;
    assert(Kmax * bits <= 62);
    uint64_t cell_mask = (1ULL << bits) - 1;
    int sumA = 0; for (int x : A) sumA += x;
    double rhoA = (double)sumA / P;
    double vfold = (double)bd.sumG / (2.0 * T);
    int Lphase = P * m;
    int LP = bd.is_wire ? 0 : (bd.r9 + 2);

    printf("UNIV_UNIFIED B=%d m=%d T=%d P=%d sumA=%d rhoA=%.5f vfold=%.5f valid=%d wire=%d Kmax=%d\n",
           B, m, T, P, sumA, rhoA, vfold, (rhoA > vfold + 1e-12) ? 1 : 0, bd.is_wire ? 1 : 0, Kmax);
    fflush(stdout);

    // At K = 0: only 1 bulk state per phase (empty window w=0), no fold states
    vector<vector<UKey>> rec(Lphase);
    for (int ph = 0; ph < Lphase; ph++) rec[ph].push_back(UKey{0ULL, mk_meta(0, 0, 0, 0)});

    for (int K = 1; K <= Kmax; K++) {
        long long total_cand = 0;
        for (int ph = 0; ph < Lphase; ph++) {
            for (const UKey& uk : rec[ph]) {
                if (!get_is_fold(uk.meta)) total_cand += M + (1 + B); // M bulk extensions + (1+B) fold(K-1) states!
                else total_cand += 1; // existing fold(<K-1) kept as-is!
            }
        }
        if (total_cand > cap_states) {
            printf("  K=%2d: CAP(%lld)\n", K, total_cand); fflush(stdout);
            break;
        }
        int N = (int)total_cand;
        vector<uint64_t> bg_code(Lphase, 0ULL);
        vector<uint8_t> bg0(Lphase, 0);
        for (int p = 0; p < P; p++) {
            int t = p % T;
            for (int rho = 0; rho < m; rho++) {
                int ph = p * m + rho;
                uint64_t code = 0;
                for (int i = 0; i < K; i++) code |= ((uint64_t)bd.rows[t][modp(rho + i, m)] << (i * bits));
                bg_code[ph] = code;
                bg0[ph] = (uint8_t)bd.rows[t][rho];
            }
        }

        vector<unordered_map<UKey, int32_t, UKeyHash>> id_of(Lphase);
        vector<int32_t> node_ph; node_ph.reserve(N);
        vector<UKey> node_k; node_k.reserve(N);
        int shift = (K - 1) * bits;

        for (int ph = 0; ph < Lphase; ph++) {
            id_of[ph].reserve(rec[ph].size() * (M + B + 2));
            for (const UKey& prev : rec[ph]) {
                if (!get_is_fold(prev.meta)) {
                    // 1. BULK(K) extensions
                    uint16_t mb = mk_meta(0, K, 0, 0);
                    for (int f = 0; f < M; f++) {
                        UKey uk{prev.w | ((uint64_t)f << shift), mb};
                        int32_t id = (int32_t)node_k.size();
                        id_of[ph][uk] = id; node_ph.push_back(ph); node_k.push_back(uk);
                    }
                    // 2. FOLD(K-1, par=0) and FOLD(K-1, par=1, mid=0..B-1)
                    {
                        UKey uk{prev.w, mk_meta(1, K - 1, 0, 0)};
                        int32_t id = (int32_t)node_k.size();
                        id_of[ph][uk] = id; node_ph.push_back(ph); node_k.push_back(uk);
                    }
                    for (int mid = 0; mid < B; mid++) {
                        UKey uk{prev.w, mk_meta(1, K - 1, 1, mid)};
                        int32_t id = (int32_t)node_k.size();
                        id_of[ph][uk] = id; node_ph.push_back(ph); node_k.push_back(uk);
                    }
                } else {
                    // Existing FOLD(<K-1) state
                    int32_t id = (int32_t)node_k.size();
                    id_of[ph][prev] = id; node_ph.push_back(ph); node_k.push_back(prev);
                }
            }
        }
        rec.clear();
        N = (int)node_k.size();

        vector<uint32_t> head(N + 1, 0), edges;
        edges.reserve((size_t)N * 3);
        vector<int> Sin(LP + K + 2), dl(LP + K + 2), dh(LP + K + 2), Sout(LP + K + 2);
        vector<uint32_t> local_e; local_e.reserve(128);

        for (int u = 0; u < N; u++) {
            head[u] = (uint32_t)edges.size();
            local_e.clear();
            int ph = node_ph[u];
            int p = ph / m, rho = ph % m;
            int t = p % T, np = (p + 1) % P, nt = np % T;
            int allow_a = A[p];
            UKey uk = node_k[u];
            int is_f = get_is_fold(uk.meta);

            if (!is_f) {
                // BULK(K) transition!
                int Ltot = LP + K;
                for (int i = 0; i < LP; i++) Sin[i] = bd.rows[t][modp(rho - LP + i, m)];
                for (int i = 0; i < K; i++) Sin[LP + i] = (int)((uk.w >> (i * bits)) & cell_mask);
                int c = bd.cs[t][modp(rho - LP, m)];
                for (int i = 0; i < Ltot; i++) { int z = Sin[i] + c; dl[i] = z % B; c = z / B; }
                int dh_m1 = bd.dhs[t][modp(rho - LP - 1, m)];
                int d_wire_exp = bd.is_wire ? bd.ds[t][0] : -1;

                for (int d_right = 0; d_right <= 1; d_right++) {
                    int d = d_right;
                    for (int i = Ltot - 1; i >= 0; i--) { int z = Sin[i] + d; dh[i] = z % B; d = z / B; }
                    if (bd.is_wire && d != d_wire_exp) continue;
                    if (bd.g[t] == 0) { for (int i = 0; i < Ltot; i++) Sout[i] = dl[i] + dh[i]; }
                    else { Sout[0] = dl[0] + dh_m1; for (int i = 1; i < Ltot; i++) Sout[i] = dl[i] + dh[i - 1]; }
                    bool ok0 = true;
                    for (int i = 0; i < LP; i++) if (Sout[i] != bd.rows[nt][modp(rho - LP + i, m)]) { ok0 = false; break; }
                    if (!ok0) continue;

                    // a = 0 -> ALWAYS stays BULK(K)
                    {
                        int nph = np * m + rho;
                        uint64_t nw = 0;
                        for (int i = 0; i < K; i++) nw |= ((uint64_t)Sout[LP + i] << (i * bits));
                        auto it = id_of[nph].find(UKey{nw, mk_meta(0, K, 0, 0)});
                        if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 0u);
                    }
                    // a = 1 (if allow_a && Sout[LP] == bg) -> can go to BULK(K) OR FOLD(K-1, par=0/1)!
                    if (allow_a && Sout[LP] == bd.rows[nt][rho]) {
                        int nrho = modp(rho + 1, m);
                        int nph = np * m + nrho;
                        uint64_t base_nw = 0;
                        for (int i = 0; i < K - 1; i++) base_nw |= ((uint64_t)Sout[LP + 1 + i] << (i * bits));
                        // To BULK(K)
                        uint16_t mb = mk_meta(0, K, 0, 0);
                        for (int f = 0; f < M; f++) {
                            auto it = id_of[nph].find(UKey{base_nw | ((uint64_t)f << shift), mb});
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                        }
                        // To FOLD(K-1, par=0) (possible if r(t)=K, H(t+1)=H(t), par'=0, i.e. g[t]==0!)
                        if (bd.g[t] == 0) {
                            auto it = id_of[nph].find(UKey{base_nw, mk_meta(1, K - 1, 0, 0)});
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                        }
                        // To FOLD(K-1, par=1, mid=0..B-1) (possible if g[t]==0 and par=1, OR g[t]==1 and par=0 -> mid'=dh[Ltot-1]!)
                        if (bd.g[t] == 0) {
                            for (int mid = 0; mid < B; mid++) {
                                auto it = id_of[nph].find(UKey{base_nw, mk_meta(1, K - 1, 1, mid)});
                                if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                            }
                        } else {
                            // g[t]==1, par=0 -> par'=1, H'=H, r'=K-1, and new middle digit is dh[Ltot - 1]!
                            int nmid = dh[Ltot - 1];
                            auto it = id_of[nph].find(UKey{base_nw, mk_meta(1, K - 1, 1, nmid)});
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                        }
                    }
                }
            } else {
                // FOLD(L, par, mid) EXACT DETERMINISTIC transition!
                int L = get_len(uk.meta), par = get_par(uk.meta), mid = get_mid(uk.meta);
                int Ltot = LP + L;
                for (int i = 0; i < LP; i++) Sin[i] = bd.rows[t][modp(rho - LP + i, m)];
                for (int i = 0; i < L; i++) Sin[LP + i] = (int)((uk.w >> (i * bits)) & cell_mask);
                int c = bd.cs[t][modp(rho - LP, m)];
                for (int i = 0; i < Ltot; i++) { int z = Sin[i] + c; dl[i] = z % B; c = z / B; }
                int d_fold = c, dmid_out = 0;
                if (par == 1) {
                    int zm = 2 * mid + c;
                    dmid_out = zm % B;
                    d_fold = zm / B;
                }
                int d = d_fold;
                for (int i = Ltot - 1; i >= 0; i--) { int z = Sin[i] + d; dh[i] = z % B; d = z / B; }
                if (bd.is_wire && d != bd.ds[t][0]) {
                    // Wire carry mismatch -> dead!
                } else {
                    int dh_m1 = bd.dhs[t][modp(rho - LP - 1, m)];
                    int nL = L, npar = par, nmid = 0;
                    if (bd.g[t] == 0) {
                        for (int i = 0; i < Ltot; i++) Sout[i] = dl[i] + dh[i];
                        nL = L; npar = par; nmid = (par == 1) ? dmid_out : 0;
                    } else {
                        if (Ltot > 0) {
                            Sout[0] = dl[0] + dh_m1;
                            for (int i = 1; i < Ltot; i++) Sout[i] = dl[i] + dh[i - 1];
                        }
                        if (par == 0) {
                            nL = L; npar = 1;
                            nmid = (Ltot > 0) ? dh[Ltot - 1] : dh_m1;
                        } else {
                            nL = L + 1; npar = 0; nmid = 0;
                            int last_dh = (Ltot > 0) ? dh[Ltot - 1] : dh_m1;
                            Sout[Ltot] = dmid_out + last_dh;
                        }
                    }
                    bool ok0 = true;
                    for (int i = 0; i < LP; i++) if (Sout[i] != bd.rows[nt][modp(rho - LP + i, m)]) { ok0 = false; break; }
                    if (ok0) {
                        // a = 0
                        {
                            int nph = np * m + rho;
                            uint64_t nw = 0;
                            for (int i = 0; i < nL; i++) nw |= ((uint64_t)Sout[LP + i] << (i * bits));
                            UKey dst = (nL == K) ? UKey{nw, mk_meta(0, K, 0, 0)} : UKey{nw, mk_meta(1, nL, npar, nmid)};
                            auto it = id_of[nph].find(dst);
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 0u);
                        }
                        // a = 1 (allowed if allow_a && nL >= 1 && Sout[LP] == bg_next[rho])
                        if (allow_a && nL >= 1 && Sout[LP] == bd.rows[nt][rho]) {
                            int nrho = modp(rho + 1, m);
                            int nph = np * m + nrho;
                            int nL2 = nL - 1; // < K always!
                            uint64_t nw = 0;
                            for (int i = 0; i < nL2; i++) nw |= ((uint64_t)Sout[LP + 1 + i] << (i * bits));
                            UKey dst{nw, mk_meta(1, nL2, npar, nmid)};
                            auto it = id_of[nph].find(dst);
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                        }
                    }
                }
            }

            if (local_e.size() > 1) {
                sort(local_e.begin(), local_e.end());
                local_e.erase(unique(local_e.begin(), local_e.end()), local_e.end());
            }
            for (uint32_t e : local_e) edges.push_back(e);
        }
        head[N] = (uint32_t)edges.size();
        id_of.clear();

        int num_sccs = 0;
        auto comp = tarjan_csr(N, head, edges, num_sccs);
        vector<vector<int>> scc_nodes(num_sccs);
        vector<int> local_id(N, -1);
        vector<long long> scc_f0(num_sccs, 0), scc_a1(num_sccs, 0), scc_bg(num_sccs, 0), scc_fold(num_sccs, 0);
        for (int u = 0; u < N; u++) {
            int cid = comp[u];
            if (cid < 0) continue;
            local_id[u] = scc_nodes[cid].size();
            scc_nodes[cid].push_back(u);
            int ph = node_ph[u];
            UKey uk = node_k[u];
            int is_f = get_is_fold(uk.meta);
            int len = get_len(uk.meta);
            if (is_f) scc_fold[cid]++;
            bool is_front = is_f ? (len == 0 || ((uint8_t)(uk.w & cell_mask) != bg0[ph]))
                                 : ((uint8_t)(uk.w & cell_mask) != bg0[ph]);
            if (is_front) scc_f0[cid]++;
            if (!is_f && uk.w == bg_code[ph]) scc_bg[cid]++;
            for (uint32_t ei = head[u]; ei < head[u + 1]; ei++) {
                if ((edges[ei] & 1u) && comp[edges[ei] >> 1] == cid) scc_a1[cid]++;
            }
        }

        vector<uint8_t> scc_valid(num_sccs, 0);
        int valid_f0_sccs = 0, valid_growing = 0, killed_mumin = 0;
        long long valid_f0 = 0, valid_fold = 0;
        for (int c = 0; c < num_sccs; c++) {
            if (scc_f0[c] == 0) { scc_valid[c] = 1; continue; }
            if (scc_bg[c] > 0 || scc_a1[c] == 0) {
                scc_valid[c] = 1;
                valid_f0_sccs++;
                valid_f0 += scc_f0[c];
                valid_fold += scc_fold[c];
                if (scc_a1[c] > 0) valid_growing++;
            } else {
                bool ok = has_cycle_mean_le_csr(scc_nodes[c], local_id, head, edges, c, comp, bd.sumG, 2LL * T);
                if (ok) {
                    scc_valid[c] = 1;
                    valid_f0_sccs++;
                    valid_f0 += scc_f0[c];
                    valid_fold += scc_fold[c];
                    valid_growing++;
                } else {
                    killed_mumin++;
                    printf("        *** KILLED SCC#%d (sz=%zu f0=%lld fold=%lld a1=%lld) BY mu_min > v_fold! ***\n",
                           c, scc_nodes[c].size(), scc_f0[c], scc_fold[c], scc_a1[c]);
                }
            }
        }

        long long n_rec = 0, n_rec_fold = 0;
        rec.assign(Lphase, {});
        for (int u = 0; u < N; u++) {
            int cid = comp[u];
            if (cid >= 0 && scc_valid[cid]) {
                n_rec++;
                if (get_is_fold(node_k[u].meta)) n_rec_fold++;
                rec[node_ph[u]].push_back(node_k[u]);
            }
        }
        printf("  K=%2d: valid_f0=%lld (rec=%lld, fold_rec=%lld) valid_f0_sccs=%d valid_growing=%d killed_mumin=%d",
               K, valid_f0, n_rec, n_rec_fold, valid_f0_sccs, valid_growing, killed_mumin);
        if (valid_f0 == 0) {
            printf(" *** PROVED ZERO-CAVEAT TOTAL ALL-ORBIT NO-GO! ***");
        } else if (valid_growing == 0) {
            printf(" *** PROVED ZERO-CAVEAT GROWTH NO-GO (Delta_n <= 0)! ***");
        }
        printf("\n");
        fflush(stdout);
        if (valid_f0 == 0) break;
    }
}

static vector<int> parse_csv(const string& s) {
    vector<int> out; stringstream ss(s); string tok;
    while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
    return out;
}

int main(int argc, char** argv) {
    if (argc < 7) {
        fprintf(stderr, "Usage: %s BASE W_CSV CLOCK_STR MASK_A_STR KMAX CAP [WIRE_CD]\n", argv[0]);
        return 1;
    }
    int B = atoi(argv[1]);
    vector<int> W = parse_csv(argv[2]);
    string clk = argv[3], maskA = argv[4];
    int Kmax = atoi(argv[5]);
    long long cap = atoll(argv[6]);
    string cd = (argc > 7 && string(argv[7]) != "-") ? argv[7] : "";
    vector<int> g(clk.size()), A(maskA.size());
    for (size_t i = 0; i < clk.size(); i++) g[i] = clk[i] - '0';
    for (size_t i = 0; i < maskA.size(); i++) A[i] = maskA[i] - '0';
    Band bd = build_band(B, W, g, cd);
    run_unified(bd, A, Kmax, cap);
    return 0;
}

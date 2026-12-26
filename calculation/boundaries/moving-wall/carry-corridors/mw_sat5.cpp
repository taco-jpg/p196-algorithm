// Moving-Wall SAT Solver v5 (mw_sat5):
// - Adds exact K<=3 boundary-SCC cyclic pruning (left U and right V) + binary forbidden-pair clauses!
// - Adds `comoving` mode: monotone comoving corridor L[s] = Z + (s*D)/N, R[s] = L[s] + Wcor (dL=dR in {0,1}),
//   strictly generalizing corridor(W <= Wcor) while enabling K=3 boundary-SCC pruning on EVERY row s=0..N-1!
// - Adds `rooted` mode: direct rooted exterior B ++ V^b (no outer band U, exact MSB overflow g_t & P[s][0]>=1),
//   with K=3 right-boundary SCC pruning + 1-row forward-backward DP!
// - Preserves `twosided`, `corridor`, `rstar` from mw_sat4.
#include <bits/stdc++.h>
using namespace std;

static inline int mod_pos(int a, int m) { return ((a % m) + m) % m; }

struct BG {
    int b, n, T;
    vector<vector<int>> rows, al, be, lo, hi;
};

static BG compute_bg(int b, const vector<int>& U, const vector<int>& clock) {
    BG bg;
    bg.b = b; bg.n = U.size(); bg.T = clock.size();
    bg.rows.push_back(U);
    for (int t = 0; t < bg.T; t++) {
        const auto& x = bg.rows.back();
        int n = bg.n, st = -1;
        for (int i = 0; i < n; i++) if (x[i] != b - 1) { st = i; break; }
        assert(st != -1);
        vector<int> al(n), be(n), lo(n), hi(n), y(n);
        int a = (x[st] >= b) ? 1 : 0;
        for (int k = 1; k < n; k++) { int i = (st + k) % n; al[i] = a; a = (x[i] + a >= b) ? 1 : 0; }
        al[st] = a;
        int h = (x[st] >= b) ? 1 : 0; be[st] = h;
        for (int k = 1; k < n; k++) { int i = mod_pos(st - k, n); h = (x[i] + h >= b) ? 1 : 0; be[i] = h; }
        for (int c = 0; c < n; c++) { lo[c] = (x[c] + al[c]) % b; hi[c] = (x[c] + be[(c + 1) % n]) % b; }
        int g = clock[t];
        for (int c = 0; c < n; c++) y[c] = lo[c] + hi[mod_pos(c - g, n)];
        bg.al.push_back(move(al)); bg.be.push_back(move(be));
        bg.lo.push_back(move(lo)); bg.hi.push_back(move(hi));
        bg.rows.push_back(move(y));
    }
    return bg;
}

static vector<int> right_fronts(const BG& bg, const vector<int>& clock) {
    vector<int> rf(bg.T + 1, 0);
    for (int t = 0; t < bg.T; t++) {
        int j = mod_pos(-rf[t], bg.n);
        int sg = 0; while (bg.rows[t][mod_pos(j - 1 - sg, bg.n)] == bg.b - 1) sg++;
        rf[t + 1] = rf[t] + sg + (clock[t] ? 1 : 0);
    }
    return rf;
}
static vector<int> left_fronts(const BG& bg) {
    vector<int> lf(bg.T + 1, 0);
    for (int t = 0; t < bg.T; t++) {
        int j = mod_pos(lf[t], bg.n);
        int sg = 0; while (bg.rows[t][mod_pos(j + sg, bg.n)] == bg.b - 1) sg++;
        lf[t + 1] = lf[t] + sg;
    }
    return lf;
}

static const int CT = 1000000000;
static const int CF = -1000000000;

struct CNF {
    int nv = 0;
    bool unsat_const = false;
    vector<vector<int>> cls;
    int new_var() { return ++nv; }
    void add(const vector<int>& raw) {
        if (unsat_const) return;
        vector<int> c; c.reserve(raw.size());
        for (int l : raw) { if (l == CT) return; if (l == CF) continue; c.push_back(l); }
        if (c.empty()) { unsat_const = true; return; }
        cls.push_back(move(c));
    }
    void add_amo(const vector<int>& vs) {
        int k = vs.size();
        if (k <= 1) return;
        if (k <= 4) {
            for (int i = 0; i < k; i++)
                for (int j = i + 1; j < k; j++) add({-vs[i], -vs[j]});
            return;
        }
        int p = (int)ceil(sqrt((double)k));
        int q = (k + p - 1) / p;
        vector<int> R(p), C(q);
        for (int i = 0; i < p; i++) R[i] = new_var();
        for (int j = 0; j < q; j++) C[j] = new_var();
        for (int i = 0; i < p; i++) for (int j = i + 1; j < p; j++) add({-R[i], -R[j]});
        for (int i = 0; i < q; i++) for (int j = i + 1; j < q; j++) add({-C[i], -C[j]});
        for (int idx = 0; idx < k; idx++) {
            add({-vs[idx], R[idx / q]});
            add({-vs[idx], C[idx % q]});
        }
    }
    vector<int> alloc_domain(int sz, uint32_t mask) {
        vector<int> oh(sz, CF);
        int cnt = __builtin_popcount(mask);
        if (cnt == 0) { unsat_const = true; return oh; }
        if (cnt == 1) { oh[__builtin_ctz(mask)] = CT; return oh; }
        if (cnt == 2) {
            int v1 = __builtin_ctz(mask);
            int v2 = __builtin_ctz(mask & (mask - 1));
            int z = new_var();
            oh[v1] = z; oh[v2] = -z;
            return oh;
        }
        vector<int> vs; vs.reserve(cnt);
        for (uint32_t m = mask; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int z = new_var();
            oh[v] = z; vs.push_back(z);
        }
        add(vs);
        add_amo(vs);
        return oh;
    }
    int alloc_bit(uint8_t mask) {
        if (mask == 0) { unsat_const = true; return CF; }
        if (mask == 1) return CF;
        if (mask == 2) return CT;
        return new_var();
    }
};

// Tarjan SCC: returns mask of vertices belonging to any cycle (SCC size >= 2 or self-loop)
static vector<uint8_t> tarjan_cyclic(int N, const vector<int>& head, const vector<int>& to) {
    vector<int> idx(N, -1), low(N, 0), cid(N, -1), st;
    vector<uint8_t> onst(N, 0);
    int timer = 0, nc = 0;
    vector<pair<int, int>> work;
    for (int r = 0; r < N; r++) {
        if (idx[r] != -1) continue;
        work.push_back({r, head[r]});
        while (!work.empty()) {
            int v = work.back().first, pi = work.back().second;
            if (pi == head[v] && idx[v] == -1) { idx[v] = low[v] = timer++; st.push_back(v); onst[v] = 1; }
            bool rec = false;
            while (pi < head[v + 1]) {
                int u = to[pi++];
                if (idx[u] == -1) { work.back().second = pi; work.push_back({u, head[u]}); rec = true; break; }
                else if (onst[u]) low[v] = min(low[v], idx[u]);
            }
            if (rec) continue;
            work.pop_back();
            if (!work.empty()) low[work.back().first] = min(low[work.back().first], low[v]);
            if (low[v] == idx[v]) {
                while (true) { int u = st.back(); st.pop_back(); onst[u] = 0; cid[u] = nc; if (u == v) break; }
                nc++;
            }
        }
    }
    vector<int> csz(nc, 0);
    for (int v = 0; v < N; v++) csz[cid[v]]++;
    vector<uint8_t> cyc(N, 0);
    for (int v = 0; v < N; v++) {
        if (csz[cid[v]] >= 2) { cyc[v] = 1; continue; }
        for (int p = head[v]; p < head[v + 1]; p++) if (to[p] == v) { cyc[v] = 1; break; }
    }
    return cyc;
}

struct PairFilter {
    int s, c1, c2;
    vector<uint8_t> ok; // NL * NL
};

// Exact K-cell left-boundary cyclic SCC pruning for monotone corridor (dL[s] in {0, 1}, L[T] = L[0] + D).
// Soundness: any periodic corridor solution projects to a closed walk of length T in this graph!
template<typename FL, typename FA, typename FB>
static bool prune_left_boundary_scc(
    int b, const vector<int>& clock, const vector<int>& L, const vector<int>& R,
    FL lbgl, FA lbga, FB lbgb, bool left_rooted,
    vector<vector<uint32_t>>& xmask, vector<PairFilter>& pfilters, int Kmax = 4)
{
    int T = clock.size(), NL = 2 * b - 1;
    int minW = INT_MAX;
    for (int s = 0; s < T; s++) {
        int dL = L[s + 1] - L[s];
        if (dL < 0 || dL > 1) return true; // non-monotone: skip safely
        minW = min(minW, R[s] - L[s]);
    }
    Kmax = min(Kmax, minW);
    if (Kmax < 1) return true;

    // Pack state key = ((uint64_t)s << 32) | code, where code = w[0] + NL*(w[1] + ...)
    vector<uint64_t> states;
    for (int s = 0; s < T; s++) {
        for (uint32_t m = xmask[s][L[s]]; m; m &= m - 1) {
            int w0 = __builtin_ctz(m);
            states.push_back(((uint64_t)s << 32) | (uint64_t)w0);
        }
    }
    sort(states.begin(), states.end());

    vector<uint64_t> best_states;
    int best_K = 0;
    const int CAP = 120000;

    for (int K = 1; K <= Kmax; K++) {
        if ((int)states.size() > CAP) break;
        int N = states.size();
        if (N == 0) return false;
        vector<uint64_t> pw(K + 1, 1);
        for (int i = 1; i <= K; i++) pw[i] = pw[i - 1] * NL;

        // Prefix hubs for dL == 1 transitions
        vector<uint64_t> pkeys;
        for (int s = 0; s < T; s++) {
            int ps = (s + T - 1) % T;
            if (L[ps + 1] - L[ps] != 1) continue;
            if (K == 1) pkeys.push_back((uint64_t)s << 32);
        }
        if (K > 1) {
            for (uint64_t st : states) {
                int s = (int)(st >> 32);
                int ps = (s + T - 1) % T;
                if (L[ps + 1] - L[ps] == 1)
                    pkeys.push_back(((uint64_t)s << 32) | ((st & 0xFFFFFFFFULL) % pw[K - 1]));
            }
        }
        sort(pkeys.begin(), pkeys.end());
        pkeys.erase(unique(pkeys.begin(), pkeys.end()), pkeys.end());
        int Ntot = N + (int)pkeys.size();

        auto find_real = [&](uint64_t key) -> int {
            auto it = lower_bound(states.begin(), states.end(), key);
            return (it != states.end() && *it == key) ? (int)(it - states.begin()) : -1;
        };
        auto find_pref = [&](uint64_t key) -> int {
            auto it = lower_bound(pkeys.begin(), pkeys.end(), key);
            return (it != pkeys.end() && *it == key) ? N + (int)(it - pkeys.begin()) : -1;
        };

        vector<pair<int, int>> elist;
        elist.reserve((size_t)N * 3);
        for (int i = 0; i < N; i++) {
            int s = (int)(states[i] >> 32);
            int ps = (s + T - 1) % T;
            if (L[ps + 1] - L[ps] == 1) {
                uint64_t pk = (K == 1) ? ((uint64_t)s << 32)
                                       : (((uint64_t)s << 32) | ((states[i] & 0xFFFFFFFFULL) % pw[K - 1]));
                int hid = find_pref(pk);
                if (hid != -1) elist.push_back({hid, i});
            }
        }
        int w[8], lo[8], hi[8], y[8];
        for (int i = 0; i < N; i++) {
            int s = (int)(states[i] >> 32);
            uint64_t wc = states[i] & 0xFFFFFFFFULL;
            for (int c = 0; c < K; c++) { w[c] = wc % NL; wc /= NL; }
            int gt = clock[s], ns = (s + 1) % T, dL = L[s + 1] - L[s];
            int a = left_rooted ? 0 : lbga(s, L[s]);
            for (int c = 0; c < K; c++) { int v = w[c] + a; lo[c] = v % b; a = v / b; }
            int bexp = left_rooted ? gt : lbgb(s, L[s]);
            int Lm1 = left_rooted ? 0 : lbgl(s, L[s] - 1);
            for (int bK = 0; bK <= 1; bK++) {
                int bv = bK;
                for (int c = K - 1; c >= 0; c--) { int v = w[c] + bv; hi[c] = v % b; bv = v / b; }
                if (left_rooted) {
                    if (bv != gt) continue;
                } else {
                    if (bv != bexp && !(gt == 1 && Lm1 != b - 1)) continue;
                }
                int him1 = left_rooted ? 1 : ((Lm1 + bv) % b);
                for (int c = 0; c < K; c++) y[c] = lo[c] + (gt == 0 ? hi[c] : (c == 0 ? him1 : hi[c - 1]));
                if (dL == 0) {
                    uint64_t ny = 0, p = 1;
                    for (int c = 0; c < K; c++) { ny += (uint64_t)y[c] * p; p *= NL; }
                    int to = find_real(((uint64_t)ns << 32) | ny);
                    if (to != -1) elist.push_back({i, to});
                } else {
                    if (y[0] != lbgl(s + 1, L[s])) continue;
                    uint64_t ny = 0, p = 1;
                    for (int c = 1; c < K; c++) { ny += (uint64_t)y[c] * p; p *= NL; }
                    uint64_t pk = (K == 1) ? ((uint64_t)ns << 32) : (((uint64_t)ns << 32) | ny);
                    int hid = find_pref(pk);
                    if (hid != -1) elist.push_back({i, hid});
                }
            }
        }
        vector<int> head(Ntot + 1, 0);
        for (auto& e : elist) head[e.first + 1]++;
        for (int u = 0; u < Ntot; u++) head[u + 1] += head[u];
        vector<int> to_a(elist.size()), curp = head;
        for (auto& e : elist) to_a[curp[e.first]++] = e.second;
        elist.clear();
        auto cyc = tarjan_cyclic(Ntot, head, to_a);
        vector<uint64_t> kept;
        for (int i = 0; i < N; i++) if (cyc[i]) kept.push_back(states[i]);
        if (kept.empty()) return false;
        best_states = kept;
        best_K = K;
        if (K < Kmax) {
            states.clear();
            states.reserve(kept.size() * NL);
            for (uint64_t st : kept) {
                int s = (int)(st >> 32);
                uint32_t xm = xmask[s][L[s] + K];
                for (uint32_t m = xm; m; m &= m - 1) {
                    int z = __builtin_ctz(m);
                    states.push_back(st + (uint64_t)z * pw[K]);
                }
            }
            sort(states.begin(), states.end());
        }
    }
    if (best_K >= 1) {
        vector<vector<uint32_t>> allowed(T, vector<uint32_t>(best_K, 0));
        vector<vector<uint8_t>> pair_ok;
        if (best_K >= 2) pair_ok.assign(T, vector<uint8_t>(NL * NL, 0));
        for (uint64_t st : best_states) {
            int s = (int)(st >> 32);
            uint64_t wc = st & 0xFFFFFFFFULL;
            int w0 = -1, w1 = -1;
            for (int c = 0; c < best_K; c++) {
                int v = wc % NL; wc /= NL;
                allowed[s][c] |= 1u << v;
                if (c == 0) w0 = v;
                if (c == 1) w1 = v;
            }
            if (best_K >= 2) pair_ok[s][w0 * NL + w1] = 1;
        }
        for (int s = 0; s < T; s++) {
            for (int c = 0; c < best_K; c++) {
                xmask[s][L[s] + c] &= allowed[s][c];
                if (!xmask[s][L[s] + c]) return false;
            }
            if (best_K >= 2) pfilters.push_back({s, L[s], L[s] + 1, move(pair_ok[s])});
        }
    }
    return true;
}

// Exact K-cell right-boundary cyclic SCC pruning for monotone corridor (dR[s] in {0, 1}, R[T] = R[0] + D).
template<typename FL, typename FA, typename FB, typename FH>
static bool prune_right_boundary_scc(
    int b, const vector<int>& clock, const vector<int>& L, const vector<int>& R,
    FL rbgl, FA rbga, FB rbgb, FH rbgh,
    vector<vector<uint32_t>>& xmask, vector<PairFilter>& pfilters, int Kmax = 3)
{
    int T = clock.size(), NL = 2 * b - 1;
    int minW = INT_MAX;
    for (int s = 0; s < T; s++) {
        int dR = R[s + 1] - R[s];
        if (dR < 0 || dR > 1) return true;
        minW = min(minW, R[s] - L[s]);
    }
    Kmax = min(Kmax, minW);
    if (Kmax < 1) return true;

    // d[0] = P[R[s]-1], d[1] = P[R[s]-2], ..., d[K-1] = P[R[s]-K]
    vector<uint64_t> states;
    for (int s = 0; s < T; s++) {
        for (uint32_t m = xmask[s][R[s] - 1]; m; m &= m - 1) {
            int d0 = __builtin_ctz(m);
            states.push_back(((uint64_t)s << 32) | (uint64_t)d0);
        }
    }
    sort(states.begin(), states.end());

    vector<uint64_t> best_states;
    int best_K = 0;
    const int CAP = 180000;

    for (int K = 1; K <= Kmax; K++) {
        if ((int)states.size() > CAP) break;
        int N = states.size();
        if (N == 0) return false;
        vector<uint64_t> pw(K + 1, 1);
        for (int i = 1; i <= K; i++) pw[i] = pw[i - 1] * NL;

        auto find_real = [&](uint64_t key) -> int {
            auto it = lower_bound(states.begin(), states.end(), key);
            return (it != states.end() && *it == key) ? (int)(it - states.begin()) : -1;
        };

        vector<pair<int, int>> elist;
        elist.reserve((size_t)N * 4);
        int d_arr[8], hi_a[8], lo_a[8], ny[8];
        for (int i = 0; i < N; i++) {
            int s = (int)(states[i] >> 32);
            uint64_t dc = states[i] & 0xFFFFFFFFULL;
            for (int r = 0; r < K; r++) { d_arr[r] = dc % NL; dc /= NL; }
            int gt = clock[s], ns = (s + 1) % T, dR = R[s + 1] - R[s];
            int bv = rbgb(s, R[s]);
            for (int r = 0; r < K; r++) { int v = d_arr[r] + bv; hi_a[r] = v % b; bv = v / b; }
            int Vtop = rbgl(s, R[s]), alV = rbga(s, R[s]), hiV = rbgh(s, R[s]);
            for (int a0 = 0; a0 <= 1; a0++) {
                int av = a0;
                for (int r = K - 1; r >= 0; r--) { int v = d_arr[r] + av; lo_a[r] = v % b; av = v / b; }
                int a_out = av;
                if (Vtop == b - 1 && a_out != alV) continue;
                int y_top = ((Vtop + a_out) % b) + (gt == 0 ? hiV : hi_a[0]);
                if (dR == 0) {
                    if (y_top != rbgl(s + 1, R[s])) continue;
                    if (gt == 0) {
                        uint64_t code = 0, p = 1;
                        for (int r = 0; r < K; r++) { code += (uint64_t)(lo_a[r] + hi_a[r]) * p; p *= NL; }
                        int to = find_real(((uint64_t)ns << 32) | code);
                        if (to != -1) elist.push_back({i, to});
                    } else {
                        uint64_t base = 0, p = 1;
                        for (int r = 0; r < K - 1; r++) { base += (uint64_t)(lo_a[r] + hi_a[r + 1]) * p; p *= NL; }
                        for (int hL = 0; hL < b; hL++) {
                            uint64_t code = base + (uint64_t)(lo_a[K - 1] + hL) * p;
                            int to = find_real(((uint64_t)ns << 32) | code);
                            if (to != -1) elist.push_back({i, to});
                        }
                    }
                } else {
                    // dR == 1: d'[0] = y_top, d'[r] = lo_a[r-1] + hi_a[r-1+gt] for r=1..K-1
                    ny[0] = y_top;
                    for (int r = 1; r < K; r++) ny[r] = lo_a[r - 1] + hi_a[r - 1 + gt];
                    uint64_t code = 0, p = 1;
                    for (int r = 0; r < K; r++) { code += (uint64_t)ny[r] * p; p *= NL; }
                    int to = find_real(((uint64_t)ns << 32) | code);
                    if (to != -1) elist.push_back({i, to});
                }
            }
        }
        vector<int> head(N + 1, 0);
        for (auto& e : elist) head[e.first + 1]++;
        for (int u = 0; u < N; u++) head[u + 1] += head[u];
        vector<int> to_a(elist.size()), curp = head;
        for (auto& e : elist) to_a[curp[e.first]++] = e.second;
        elist.clear();
        auto cyc = tarjan_cyclic(N, head, to_a);
        vector<uint64_t> kept;
        for (int i = 0; i < N; i++) if (cyc[i]) kept.push_back(states[i]);
        if (kept.empty()) return false;
        best_states = kept;
        best_K = K;
        if (K < Kmax) {
            states.clear();
            states.reserve(kept.size() * NL);
            for (uint64_t st : kept) {
                int s = (int)(st >> 32);
                uint32_t xm = xmask[s][R[s] - 1 - K];
                for (uint32_t m = xm; m; m &= m - 1) {
                    int z = __builtin_ctz(m);
                    states.push_back(st + (uint64_t)z * pw[K]);
                }
            }
            sort(states.begin(), states.end());
        }
    }
    if (best_K >= 1) {
        vector<vector<uint32_t>> allowed(T, vector<uint32_t>(best_K, 0));
        vector<vector<uint8_t>> pair_ok;
        if (best_K >= 2) pair_ok.assign(T, vector<uint8_t>(NL * NL, 0));
        for (uint64_t st : best_states) {
            int s = (int)(st >> 32);
            uint64_t dc = st & 0xFFFFFFFFULL;
            int d0 = -1, d1 = -1;
            for (int r = 0; r < best_K; r++) {
                int v = dc % NL; dc /= NL;
                allowed[s][r] |= 1u << v;
                if (r == 0) d0 = v;
                if (r == 1) d1 = v;
            }
            if (best_K >= 2) pair_ok[s][d1 * NL + d0] = 1; // (c1 = R-2 = d1, c2 = R-1 = d0)
        }
        for (int s = 0; s < T; s++) {
            for (int r = 0; r < best_K; r++) {
                xmask[s][R[s] - 1 - r] &= allowed[s][r];
                if (!xmask[s][R[s] - 1 - r]) return false;
            }
            if (best_K >= 2) pfilters.push_back({s, R[s] - 2, R[s] - 1, move(pair_ok[s])});
        }
    }
    return true;
}

struct StripResult {
    vector<vector<vector<int>>> X;
    bool unsat_dp = false;
    int dp_iters = 0;
    long long free_cells_before = 0;
    long long free_cells_after = 0;
    long long bnd_pairs_forb = 0;
};

template<typename FL, typename FA, typename FB, typename RL, typename RA, typename RB, typename RH>
static StripResult encode_strip_dp(
    CNF& E, int b, const vector<int>& clock, int Ncol,
    const vector<int>& L, const vector<int>& R,
    FL lbgl, FA lbga, FB lbgb,
    RL rbgl, RA rbga, RB rbgb, RH rbgh,
    bool left_free, bool right_free, bool left_rooted, bool use_bnd_scc,
    const vector<int>& final_src, const vector<int>& final_const,
    const vector<uint32_t>& init_mask_s0)
{
    int T = clock.size(), NL = 2 * b - 1;
    uint32_t FULL = (1u << NL) - 1u;
    uint16_t FULL_D = (1u << b) - 1u;
    StripResult res;

    vector<vector<uint32_t>> xmask(T + 1, vector<uint32_t>(Ncol, FULL));
    vector<vector<uint8_t>> almask(T, vector<uint8_t>(Ncol + 1, 3));
    vector<vector<uint8_t>> bemask(T, vector<uint8_t>(Ncol + 1, 3));
    vector<vector<uint16_t>> lomask(T, vector<uint16_t>(Ncol, FULL_D));
    vector<vector<uint16_t>> himask(T, vector<uint16_t>(Ncol, FULL_D));

    for (int s = 0; s <= T; s++) {
        for (int c = 0; c < Ncol; c++) {
            if (!left_free && !left_rooted && c < L[s]) xmask[s][c] = 1u << lbgl(s, c);
            else if (!right_free && c >= R[s]) xmask[s][c] = 1u << rbgl(s, c);
            else if (s == 0) xmask[s][c] = init_mask_s0[c];
        }
        if (left_rooted) xmask[s][0] &= ~1u; // leading pair P[s][0] >= 1!
    }
    for (int c = 0; c < Ncol; c++) {
        if (final_src[c] < 0) xmask[T][c] = 1u << final_const[c];
        else {
            uint32_t m = xmask[T][c] & xmask[0][final_src[c]];
            xmask[T][c] = xmask[0][final_src[c]] = m;
            if (!m) { res.unsat_dp = true; return res; }
        }
    }
    for (int s = 0; s < T; s++)
        for (int c = 0; c < Ncol; c++)
            if (__builtin_popcount(xmask[s][c]) > 1) res.free_cells_before++;

    for (int s = 0; s < T; s++) {
        if (left_rooted) {
            almask[s][0] = 1; // al[0] == 0
            bemask[s][0] = 1u << clock[s]; // be[0] == g[s]
        } else if (!left_free) {
            int sg = 0; while (lbgl(s, L[s] - 1 - sg) == b - 1) sg++;
            for (int c = 0; c <= L[s]; c++) almask[s][c] = 1u << lbga(s, c);
            // The nonnine at L-sg-1 resets B(L-sg-1); B(L-sg) remains free.
            // Full next-row equations recover any stronger phase-specific forcing.
            for (int c = 0; c < L[s] - sg; c++) bemask[s][c] = 1u << lbgb(s, c);
        }
        if (!right_free) {
            int sg = 0; while (rbgl(s, R[s] + sg) == b - 1) sg++;
            for (int c = R[s]; c <= Ncol; c++) bemask[s][c] = 1u << rbgb(s, c);
            for (int c = R[s] + 1 + sg; c <= Ncol; c++) almask[s][c] = 1u << rbga(s, c);
        }
    }

    // 1.5 Exact K<=4 (K<=6 for rooted MSB!) cyclic boundary-SCC pruning (before 1-row DP!)
    vector<PairFilter> pfilters;
    if (use_bnd_scc) {
        if (!left_free) {
            int kL = left_rooted ? 6 : 4;
            if (!prune_left_boundary_scc(b, clock, L, R, lbgl, lbga, lbgb, left_rooted, xmask, pfilters, kL)) {
                res.unsat_dp = true; return res;
            }
        }
        if (!right_free) {
            if (!prune_right_boundary_scc(b, clock, L, R, rbgl, rbga, rbgb, rbgh, xmask, pfilters, 4)) {
                res.unsat_dp = true; return res;
            }
        }
        // Re-couple X[0] <-> X[T] after boundary pruning
        for (int c = 0; c < Ncol; c++) {
            if (final_src[c] >= 0) {
                uint32_t m = xmask[0][final_src[c]] & xmask[T][c];
                if (!m) { res.unsat_dp = true; return res; }
                xmask[0][final_src[c]] = xmask[T][c] = m;
            }
        }
    }

    // 2. Fixpoint exact 1-row forward-backward DP propagation
    vector<uint64_t> fwd(Ncol + 1), bwd(Ncol + 1);
    auto propagate_row = [&](int s) -> bool {
        bool changed = false;
        int g = clock[s];
        if (g == 0) {
            uint64_t st0 = 0;
            for (int a = 0; a <= 1; a++) if ((almask[s][0] >> a) & 1)
                for (int be = 0; be <= 1; be++) if ((bemask[s][0] >> be) & 1)
                    st0 |= 1ULL << (a | (be << 1));
            fwd[0] = st0;
            for (int c = 0; c < Ncol; c++) {
                uint64_t cur = fwd[c], nxt = 0;
                uint32_t xm = xmask[s][c], wn = xmask[s + 1][c];
                uint8_t amR = almask[s][c + 1], bmR = bemask[s][c + 1];
                for (int st = 0; st < 4; st++) {
                    if (!((cur >> st) & 1ULL)) continue;
                    int aL = st & 1, bL = st >> 1;
                    for (uint32_t m = xm; m; m &= m - 1) {
                        int v = __builtin_ctz(m);
                        int aR = (v + aL) / b;
                        if (!((amR >> aR) & 1)) continue;
                        int d1 = (v + aL) % b;
                        for (int bR = 0; bR <= 1; bR++) {
                            if (!((bmR >> bR) & 1)) continue;
                            if ((v + bR) / b != bL) continue;
                            int w = d1 + (v + bR) % b;
                            if ((wn >> w) & 1u) nxt |= 1ULL << (aR | (bR << 1));
                        }
                    }
                }
                fwd[c + 1] = nxt;
                if (!nxt) { res.unsat_dp = true; return false; }
            }
            uint64_t stN = 0;
            for (int a = 0; a <= 1; a++) if ((almask[s][Ncol] >> a) & 1)
                for (int be = 0; be <= 1; be++) if ((bemask[s][Ncol] >> be) & 1)
                    stN |= 1ULL << (a | (be << 1));
            bwd[Ncol] = stN & fwd[Ncol];
            if (!bwd[Ncol]) { res.unsat_dp = true; return false; }
            for (int c = Ncol - 1; c >= 0; c--) {
                uint64_t curL = fwd[c], curR = bwd[c + 1], prev = 0;
                uint32_t xm = xmask[s][c], wn = xmask[s + 1][c];
                uint32_t new_xm = 0, new_wn = 0;
                uint8_t new_amL = 0, new_bmL = 0, new_amR = 0, new_bmR = 0;
                for (int stL = 0; stL < 4; stL++) {
                    if (!((curL >> stL) & 1ULL)) continue;
                    int aL = stL & 1, bL = stL >> 1;
                    for (uint32_t m = xm; m; m &= m - 1) {
                        int v = __builtin_ctz(m);
                        int aR = (v + aL) / b;
                        int d1 = (v + aL) % b;
                        for (int bR = 0; bR <= 1; bR++) {
                            int stR = aR | (bR << 1);
                            if (!((curR >> stR) & 1ULL)) continue;
                            if ((v + bR) / b != bL) continue;
                            int w = d1 + (v + bR) % b;
                            if ((wn >> w) & 1u) {
                                prev |= 1ULL << stL;
                                new_xm |= 1u << v; new_wn |= 1u << w;
                                new_amL |= 1u << aL; new_bmL |= 1u << bL;
                                new_amR |= 1u << aR; new_bmR |= 1u << bR;
                            }
                        }
                    }
                }
                bwd[c] = prev;
                if (!prev || !new_xm || !new_wn) { res.unsat_dp = true; return false; }
                if (new_xm != xmask[s][c]) { xmask[s][c] = new_xm; changed = true; }
                if (new_wn != xmask[s + 1][c]) { xmask[s + 1][c] = new_wn; changed = true; }
                if (new_amL != almask[s][c]) { almask[s][c] = new_amL; changed = true; }
                if (new_bmL != bemask[s][c]) { bemask[s][c] = new_bmL; changed = true; }
                if (new_amR != almask[s][c + 1]) { almask[s][c + 1] = new_amR; changed = true; }
                if (new_bmR != bemask[s][c + 1]) { bemask[s][c + 1] = new_bmR; changed = true; }
            }
        } else {
            uint64_t st0 = 0;
            if (left_free) {
                for (int h = 0; h < b; h++)
                    for (int a = 0; a <= 1; a++) if ((almask[s][0] >> a) & 1)
                        for (int be = 0; be <= 1; be++) if ((bemask[s][0] >> be) & 1)
                            st0 |= 1ULL << (h * 4 + a + (be << 1));
            } else {
                int vm1 = left_rooted ? 0 : lbgl(s, -1);
                for (int a = 0; a <= 1; a++) if ((almask[s][0] >> a) & 1)
                    for (int be = 0; be <= 1; be++) if ((bemask[s][0] >> be) & 1) {
                        int hm1 = (vm1 + be) % b;
                        st0 |= 1ULL << (hm1 * 4 + a + (be << 1));
                    }
            }
            fwd[0] = st0;
            for (int c = 0; c < Ncol; c++) {
                uint64_t cur = fwd[c], nxt = 0;
                uint32_t xm = xmask[s][c], wn = xmask[s + 1][c];
                uint8_t amR = almask[s][c + 1], bmR = bemask[s][c + 1];
                uint16_t lm = lomask[s][c], hm = himask[s][c];
                for (uint64_t cm = cur; cm; cm &= cm - 1) {
                    int st = __builtin_ctzll(cm);
                    int hprev = st >> 2, aL = st & 1, bL = (st >> 1) & 1;
                    for (uint32_t m = xm; m; m &= m - 1) {
                        int v = __builtin_ctz(m);
                        int lo = (v + aL) % b;
                        if (!((lm >> lo) & 1u)) continue;
                        int w = lo + hprev;
                        if (!((wn >> w) & 1u)) continue;
                        int aR = (v + aL) / b;
                        if (!((amR >> aR) & 1)) continue;
                        for (int bR = 0; bR <= 1; bR++) {
                            if (!((bmR >> bR) & 1)) continue;
                            if ((v + bR) / b != bL) continue;
                            int hi = (v + bR) % b;
                            if (!((hm >> hi) & 1u)) continue;
                            nxt |= 1ULL << (hi * 4 + aR + (bR << 1));
                        }
                    }
                }
                fwd[c + 1] = nxt;
                if (!nxt) { res.unsat_dp = true; return false; }
            }
            uint64_t stN = 0;
            for (int h = 0; h < b; h++)
                for (int a = 0; a <= 1; a++) if ((almask[s][Ncol] >> a) & 1)
                    for (int be = 0; be <= 1; be++) if ((bemask[s][Ncol] >> be) & 1)
                        stN |= 1ULL << (h * 4 + a + (be << 1));
            bwd[Ncol] = stN & fwd[Ncol];
            if (!bwd[Ncol]) { res.unsat_dp = true; return false; }
            for (int c = Ncol - 1; c >= 0; c--) {
                uint64_t curL = fwd[c], curR = bwd[c + 1], prev = 0;
                uint32_t xm = xmask[s][c], wn = xmask[s + 1][c];
                uint16_t lm = lomask[s][c], hm = himask[s][c];
                uint32_t new_xm = 0, new_wn = 0;
                uint16_t new_lm = 0, new_hm = 0;
                uint8_t new_amL = 0, new_bmL = 0, new_amR = 0, new_bmR = 0;
                for (uint64_t cm = curL; cm; cm &= cm - 1) {
                    int stL = __builtin_ctzll(cm);
                    int hprev = stL >> 2, aL = stL & 1, bL = (stL >> 1) & 1;
                    for (uint32_t m = xm; m; m &= m - 1) {
                        int v = __builtin_ctz(m);
                        int lo = (v + aL) % b;
                        if (!((lm >> lo) & 1u)) continue;
                        int w = lo + hprev;
                        if (!((wn >> w) & 1u)) continue;
                        int aR = (v + aL) / b;
                        for (int bR = 0; bR <= 1; bR++) {
                            if ((v + bR) / b != bL) continue;
                            int hi = (v + bR) % b;
                            if (!((hm >> hi) & 1u)) continue;
                            int stR = hi * 4 + aR + (bR << 1);
                            if (!((curR >> stR) & 1ULL)) continue;
                            prev |= 1ULL << stL;
                            new_xm |= 1u << v; new_wn |= 1u << w;
                            new_lm |= 1u << lo; new_hm |= 1u << hi;
                            new_amL |= 1u << aL; new_bmL |= 1u << bL;
                            new_amR |= 1u << aR; new_bmR |= 1u << bR;
                        }
                    }
                }
                bwd[c] = prev;
                if (!prev || !new_xm || !new_wn) { res.unsat_dp = true; return false; }
                if (new_xm != xmask[s][c]) { xmask[s][c] = new_xm; changed = true; }
                if (new_wn != xmask[s + 1][c]) { xmask[s + 1][c] = new_wn; changed = true; }
                if (new_lm != lomask[s][c]) { lomask[s][c] = new_lm; changed = true; }
                if (new_hm != himask[s][c]) { himask[s][c] = new_hm; changed = true; }
                if (new_amL != almask[s][c]) { almask[s][c] = new_amL; changed = true; }
                if (new_bmL != bemask[s][c]) { bemask[s][c] = new_bmL; changed = true; }
                if (new_amR != almask[s][c + 1]) { almask[s][c + 1] = new_amR; changed = true; }
                if (new_bmR != bemask[s][c + 1]) { bemask[s][c + 1] = new_bmR; changed = true; }
            }
        }
        return changed;
    };

    for (int iter = 0; iter < 200; iter++) {
        res.dp_iters = iter + 1;
        bool any = false;
        for (int s = T - 1; s >= 0; s--) { if (propagate_row(s)) any = true; if (res.unsat_dp) return res; }
        for (int c = 0; c < Ncol; c++) if (final_src[c] >= 0) {
            int j = final_src[c];
            uint32_t m = xmask[0][j] & xmask[T][c];
            if (!m) { res.unsat_dp = true; return res; }
            if (m != xmask[0][j]) { xmask[0][j] = m; any = true; }
            if (m != xmask[T][c]) { xmask[T][c] = m; any = true; }
        }
        for (int s = 0; s < T; s++) { if (propagate_row(s)) any = true; if (res.unsat_dp) return res; }
        for (int c = 0; c < Ncol; c++) if (final_src[c] >= 0) {
            int j = final_src[c];
            uint32_t m = xmask[0][j] & xmask[T][c];
            if (!m) { res.unsat_dp = true; return res; }
            if (m != xmask[0][j]) { xmask[0][j] = m; any = true; }
            if (m != xmask[T][c]) { xmask[T][c] = m; any = true; }
        }
        // Also propagate unary domains through pair filters!
        for (const auto& pf : pfilters) {
            uint32_t m1 = xmask[pf.s][pf.c1], m2 = xmask[pf.s][pf.c2];
            uint32_t n1 = 0, n2 = 0;
            for (uint32_t a = m1; a; a &= a - 1) {
                int v1 = __builtin_ctz(a);
                for (uint32_t b2 = m2; b2; b2 &= b2 - 1) {
                    int v2 = __builtin_ctz(b2);
                    if (pf.ok[v1 * NL + v2]) { n1 |= 1u << v1; n2 |= 1u << v2; }
                }
            }
            if (!n1 || !n2) { res.unsat_dp = true; return res; }
            if (n1 != m1) { xmask[pf.s][pf.c1] = n1; any = true; }
            if (n2 != m2) { xmask[pf.s][pf.c2] = n2; any = true; }
        }
        if (!any) break;
    }

    // 3. Sparse SAT variable allocation
    res.X.resize(T + 1, vector<vector<int>>(Ncol));
    for (int s = 0; s < T; s++) {
        for (int c = 0; c < Ncol; c++) {
            if (__builtin_popcount(xmask[s][c]) > 1) res.free_cells_after++;
            res.X[s][c] = E.alloc_domain(NL, xmask[s][c]);
        }
    }
    for (int c = 0; c < Ncol; c++) {
        if (final_src[c] >= 0) res.X[T][c] = res.X[0][final_src[c]];
        else res.X[T][c] = E.alloc_domain(NL, xmask[T][c]);
    }

    // 3.5 Emit binary forbidden-pair clauses from boundary SCC pruning!
    for (const auto& pf : pfilters) {
        uint32_t m1 = xmask[pf.s][pf.c1], m2 = xmask[pf.s][pf.c2];
        if (__builtin_popcount(m1) <= 1 || __builtin_popcount(m2) <= 1) continue;
        for (uint32_t a = m1; a; a &= a - 1) {
            int v1 = __builtin_ctz(a);
            for (uint32_t b2 = m2; b2; b2 &= b2 - 1) {
                int v2 = __builtin_ctz(b2);
                if (!pf.ok[v1 * NL + v2]) {
                    E.add({-res.X[pf.s][pf.c1][v1], -res.X[pf.s][pf.c2][v2]});
                    res.bnd_pairs_forb++;
                }
            }
        }
    }

    // 4. Emit sparse transition clauses
    for (int s = 0; s < T; s++) {
        int g = clock[s];
        vector<int> al(Ncol + 1), be(Ncol + 1);
        for (int c = 0; c <= Ncol; c++) {
            al[c] = E.alloc_bit(almask[s][c]);
            be[c] = E.alloc_bit(bemask[s][c]);
        }
        for (int c = 0; c < Ncol; c++) {
            if (__builtin_popcount(xmask[s][c]) == 1 &&
                __builtin_popcount(almask[s][c]) == 1 && __builtin_popcount(almask[s][c + 1]) == 1 &&
                __builtin_popcount(bemask[s][c]) == 1 && __builtin_popcount(bemask[s][c + 1]) == 1)
                continue;
            const auto& xc = res.X[s][c];
            for (uint32_t m = xmask[s][c]; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                int x = xc[v];
                if (v == b - 1) {
                    E.add({-x, -al[c], al[c + 1]}); E.add({-x, al[c], -al[c + 1]});
                    E.add({-x, -be[c + 1], be[c]}); E.add({-x, be[c + 1], -be[c]});
                } else if (v < b - 1) {
                    E.add({-x, -al[c + 1]}); E.add({-x, -be[c]});
                } else {
                    E.add({-x, al[c + 1]}); E.add({-x, be[c]});
                }
            }
        }
        if (g == 0) {
            for (int c = 0; c < Ncol; c++) {
                if (__builtin_popcount(xmask[s][c]) == 1 && __builtin_popcount(xmask[s + 1][c]) == 1 &&
                    __builtin_popcount(almask[s][c]) == 1 && __builtin_popcount(bemask[s][c + 1]) == 1)
                    continue;
                const auto& xc = res.X[s][c];
                const auto& xn = res.X[s + 1][c];
                for (uint32_t m = xmask[s][c]; m; m &= m - 1) {
                    int v = __builtin_ctz(m);
                    for (int a = 0; a <= 1; a++) {
                        if (!((almask[s][c] >> a) & 1)) continue;
                        int d1 = (v + a) % b;
                        for (int bb = 0; bb <= 1; bb++) {
                            if (!((bemask[s][c + 1] >> bb) & 1)) continue;
                            int w = d1 + (v + bb) % b;
                            E.add({-xc[v], a ? -al[c] : al[c], bb ? -be[c + 1] : be[c + 1], xn[w]});
                        }
                    }
                }
                if (b % 2 == 0 && (__builtin_popcount(almask[s][c]) > 1 || __builtin_popcount(bemask[s][c + 1]) > 1)) {
                    for (uint32_t m = xmask[s + 1][c]; m; m &= m - 1) {
                        int w = __builtin_ctz(m);
                        if (w % 2 == 0) {
                            E.add({-xn[w], -al[c], be[c + 1]}); E.add({-xn[w], al[c], -be[c + 1]});
                        } else {
                            E.add({-xn[w], al[c], be[c + 1]}); E.add({-xn[w], -al[c], -be[c + 1]});
                        }
                    }
                }
            }
        } else {
            vector<vector<int>> lo(Ncol), hi(Ncol);
            vector<int> hlv;
            if (left_free) hlv = E.alloc_domain(b, (1u << b) - 1u);
            for (int c = 0; c < Ncol; c++) {
                lo[c] = E.alloc_domain(b, lomask[s][c]);
                hi[c] = E.alloc_domain(b, himask[s][c]);
                if (__builtin_popcount(xmask[s][c]) == 1 &&
                    __builtin_popcount(almask[s][c]) == 1 && __builtin_popcount(bemask[s][c + 1]) == 1)
                    continue;
                const auto& xc = res.X[s][c];
                for (uint32_t m = xmask[s][c]; m; m &= m - 1) {
                    int v = __builtin_ctz(m);
                    for (int a = 0; a <= 1; a++) {
                        if ((almask[s][c] >> a) & 1)
                            E.add({-xc[v], a ? -al[c] : al[c], lo[c][(v + a) % b]});
                        if ((bemask[s][c + 1] >> a) & 1)
                            E.add({-xc[v], a ? -be[c + 1] : be[c + 1], hi[c][(v + a) % b]});
                    }
                }
            }
            for (int c = 0; c < Ncol; c++) {
                const auto& xn = res.X[s + 1][c];
                if (c == 0) {
                    if (left_free) {
                        for (uint16_t m1 = lomask[s][0]; m1; m1 &= m1 - 1) {
                            int d1 = __builtin_ctz(m1);
                            for (int d2 = 0; d2 < b; d2++) E.add({-lo[0][d1], -hlv[d2], xn[d1 + d2]});
                        }
                    } else {
                        int vm1 = left_rooted ? 0 : lbgl(s, -1);
                        for (uint16_t m1 = lomask[s][0]; m1; m1 &= m1 - 1) {
                            int d1 = __builtin_ctz(m1);
                            for (int b0 = 0; b0 <= 1; b0++) {
                                if (!((bemask[s][0] >> b0) & 1)) continue;
                                int d2 = (vm1 + b0) % b;
                                E.add({-lo[0][d1], b0 ? -be[0] : be[0], xn[d1 + d2]});
                            }
                        }
                    }
                } else {
                    if (__builtin_popcount(lomask[s][c]) == 1 && __builtin_popcount(himask[s][c - 1]) == 1 &&
                        __builtin_popcount(xmask[s + 1][c]) == 1) continue;
                    for (uint16_t m1 = lomask[s][c]; m1; m1 &= m1 - 1) {
                        int d1 = __builtin_ctz(m1);
                        for (uint16_t m2 = himask[s][c - 1]; m2; m2 &= m2 - 1) {
                            int d2 = __builtin_ctz(m2);
                            E.add({-lo[c][d1], -hi[c - 1][d2], xn[d1 + d2]});
                        }
                    }
                }
            }
        }
    }
    return res;
}

static void write_dimacs(const CNF& E, const string& fn) {
    FILE* f = fopen(fn.c_str(), "w");
    fprintf(f, "p cnf %d %zu\n", E.nv, E.cls.size());
    for (const auto& c : E.cls) {
        for (int l : c) fprintf(f, "%d ", l);
        fprintf(f, "0\n");
    }
    fclose(f);
}

static int solve_cnf(const CNF& E, int timeout_s, const string& solver, vector<char>& model) {
    if (E.unsat_const) return 0;
    if (solver.rfind("cnf:", 0) == 0) { write_dimacs(E, solver.substr(4)); return -2; }
    static atomic<int> seq{0};
    string fn = "/tmp/mwsat5_" + to_string(getpid()) + "_" + to_string(++seq) + ".cnf";
    write_dimacs(E, fn);
    int res = -1;
    model.assign(E.nv + 1, 0);
    if (solver == "minisat") {
        string out_fn = fn + ".out";
        string cmd = "timeout " + to_string(timeout_s) + " minisat -verb=0 " + fn + " " + out_fn + " >/dev/null 2>&1";
        int rc = system(cmd.c_str()); (void)rc;
        FILE* fo = fopen(out_fn.c_str(), "r");
        if (fo) {
            char line[64];
            if (fgets(line, sizeof(line), fo)) {
                if (strncmp(line, "UNSAT", 5) == 0) res = 0;
                else if (strncmp(line, "SAT", 3) == 0) {
                    res = 1; long v;
                    while (fscanf(fo, "%ld", &v) == 1) if (v > 0 && v <= E.nv) model[v] = 1;
                }
            }
            fclose(fo); remove(out_fn.c_str());
        }
    } else {
        string cmd = "cadical -q -t " + to_string(timeout_s) + " " + fn;
        FILE* p = popen(cmd.c_str(), "r");
        char buf[8192];
        while (fgets(buf, sizeof(buf), p)) {
            if (buf[0] == 's') {
                if (strstr(buf, "UNSATISFIABLE")) res = 0;
                else if (strstr(buf, "SATISFIABLE")) res = 1;
            } else if (buf[0] == 'v') {
                char* s = buf + 1;
                while (*s) {
                    char* end; long v = strtol(s, &end, 10);
                    if (end == s) { s++; continue; }
                    s = end;
                    if (v > 0 && v <= E.nv) model[v] = 1;
                }
            }
        }
        pclose(p);
    }
    remove(fn.c_str());
    return res;
}

static vector<int> parse_csv(const string& s) {
    vector<int> out; stringstream ss(s); string tok;
    while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
    return out;
}
static vector<int> make_clock(const string& s, int N) {
    vector<int> c(N); for (int t = 0; t < N; t++) c[t] = s[t % s.size()] - '0'; return c;
}
static int decode_oh(const vector<int>& oh, const vector<char>& mod) {
    for (int v = 0; v < (int)oh.size(); v++) {
        int l = oh[v];
        if (l == CT) return v;
        if (l != CF) { if ((l > 0 && mod[l]) || (l < 0 && !mod[-l])) return v; }
    }
    return -1;
}

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    string mode = argv[1];
    auto dummy = [](int,int){ return 0; };

    if (mode == "rooted") {
        // Usage: mw_sat5 rooted b V_csv clk N W [timeout=15] [solver=minisat] [Wcor=W]
        int b = atoi(argv[2]); auto V = parse_csv(argv[3]); string cstr = argv[4];
        int N = atoi(argv[5]), W = atoi(argv[6]);
        int timeout_s = (argc >= 8) ? atoi(argv[7]) : 15;
        string solver = (argc >= 9) ? argv[8] : "minisat";
        int Wcor = (argc >= 10) ? atoi(argv[9]) : W;
        auto clock = make_clock(cstr, N); int v = V.size();
        auto bgV = compute_bg(b, V, clock);
        for (int k = 0; k < v; k++) if (bgV.rows[N][k] != V[k]) { printf("ERROR V phase lock failed\n"); return 2; }
        auto lfV = left_fronts(bgV);
        int Ncol = Wcor + max(v + 2, lfV[N] + 2);
        vector<int> L(N + 1, 0), R(N + 1, Wcor);
        int NL = 2 * b - 1; uint32_t FULL = (1u << NL) - 1u;
        vector<int> fsrc(Ncol, -1), fconst(Ncol, 0);
        for (int c = 0; c < Ncol; c++) {
            if (c < Wcor) fsrc[c] = c;
            else fconst[c] = bgV.rows[N][mod_pos(c - Wcor, v)];
        }
        vector<uint32_t> m0(Ncol, FULL);
        auto rbgl = [&](int s, int c){ return bgV.rows[s][mod_pos(c - Wcor, v)]; };
        auto rbga = [&](int s, int c){ return bgV.al[s][mod_pos(c - Wcor, v)]; };
        auto rbgb = [&](int s, int c){ return bgV.be[s][mod_pos(c - Wcor, v)]; };
        auto rbgh = [&](int s, int c){ return bgV.hi[s][mod_pos(c - Wcor, v)]; };
        auto t0 = chrono::steady_clock::now();
        CNF E;
        auto sr = encode_strip_dp(E, b, clock, Ncol, L, R, dummy, dummy, dummy,
                                  rbgl, rbga, rbgb, rbgh, false, false, true, true, fsrc, fconst, m0);
        vector<char> mod;
        int ans = sr.unsat_dp ? 0 : solve_cnf(E, timeout_s, solver, mod);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("ROOTED %s vars=%d cls=%zu cells=%lld->%lld pairs=%lld dp=%d time=%.2fs",
               ans == 1 ? "SAT" : (ans == 0 ? "UNSAT" : (ans == -2 ? "WRITTEN" : "TIMEOUT")),
               E.nv, E.cls.size(), sr.free_cells_before, sr.free_cells_after, sr.bnd_pairs_forb, sr.dp_iters, dt);
        if (ans == 1) { printf(" B="); for (int c = 0; c < Wcor; c++) printf("%d%s", decode_oh(sr.X[0][c], mod), c + 1 < Wcor ? "," : ""); }
        printf("\n"); return 0;
    } else if (mode == "comoving" || mode == "twosided" || mode == "corridor") {
        // comoving: mw_sat5 comoving b U_csv V_csv clk N D Wcor [timeout=15] [solver=minisat]
        // corridor: mw_sat5 corridor b U_csv V_csv clk N D W Wcor [timeout=15] [solver=minisat]
        // twosided: mw_sat5 twosided b U_csv V_csv clk N D W [timeout=15] [solver=minisat]
        int b = atoi(argv[2]); auto U = parse_csv(argv[3]); auto V = parse_csv(argv[4]); string cstr = argv[5];
        int N = atoi(argv[6]), D = atoi(argv[7]);
        int W = atoi(argv[8]), Wcor = W, argi = 9;
        if (mode == "corridor") { Wcor = atoi(argv[argi++]); }
        int timeout_s = (argc > argi) ? atoi(argv[argi++]) : 15;
        string solver = (argc > argi) ? argv[argi++] : "minisat";
        auto clock = make_clock(cstr, N); int u = U.size(), v = V.size();
        auto bgU = compute_bg(b, U, clock); auto bgV = compute_bg(b, V, clock);
        for (int k = 0; k < u; k++) if (bgU.rows[N][(k + D) % u] != U[k]) { printf("ERROR U phase lock failed\n"); return 2; }
        for (int k = 0; k < v; k++) if (bgV.rows[N][(k + D) % v] != V[k]) { printf("ERROR V phase lock failed\n"); return 2; }
        auto rfU = right_fronts(bgU, clock); auto lfV = left_fronts(bgV);
        int Z = (mode == "comoving") ? (u + 2) : rfU[N];
        int Rpad = (mode == "comoving") ? (D + v + 2) : max(lfV[N], D);
        int Ncol = Z + W + Rpad;
        vector<int> L(N + 1), R(N + 1);
        for (int s = 0; s <= N; s++) {
            if (mode == "comoving") {
                int sh = (s * D) / N;
                L[s] = Z + sh;
                R[s] = Z + sh + W;
            } else {
                L[s] = Z - rfU[s];
                R[s] = min(Ncol, Z + W + lfV[s]);
                if (mode == "corridor" && s > 0 && s < N) {
                    int sh = (s * D + N / 2) / N;
                    int extraL = (Wcor - W) / 2;
                    int extraR = Wcor - W - extraL;
                    L[s] = max(L[s], Z + sh - extraL);
                    R[s] = min(R[s], Z + sh + W + extraR);
                }
            }
        }
        int NL = 2 * b - 1; uint32_t FULL = (1u << NL) - 1u;
        vector<int> fsrc(Ncol, -1), fconst(Ncol, 0);
        for (int c = 0; c < Ncol; c++) {
            if (c < Z + D) fconst[c] = bgU.rows[N][mod_pos(c - Z, u)];
            else if (c >= Z + D + W) fconst[c] = bgV.rows[N][mod_pos(c - (Z + W), v)];
            else fsrc[c] = c - D;
        }
        vector<uint32_t> m0(Ncol, FULL);
        auto lbgl = [&](int s, int c){ return bgU.rows[s][mod_pos(c - Z, u)]; };
        auto lbga = [&](int s, int c){ return bgU.al[s][mod_pos(c - Z, u)]; };
        auto lbgb = [&](int s, int c){ return bgU.be[s][mod_pos(c - Z, u)]; };
        auto rbgl = [&](int s, int c){ return bgV.rows[s][mod_pos(c - (Z + W), v)]; };
        auto rbga = [&](int s, int c){ return bgV.al[s][mod_pos(c - (Z + W), v)]; };
        auto rbgb = [&](int s, int c){ return bgV.be[s][mod_pos(c - (Z + W), v)]; };
        auto rbgh = [&](int s, int c){ return bgV.hi[s][mod_pos(c - (Z + W), v)]; };
        auto t0 = chrono::steady_clock::now();
        CNF E;
        bool use_scc = (mode == "comoving");
        auto sr = encode_strip_dp(E, b, clock, Ncol, L, R, lbgl, lbga, lbgb,
                                  rbgl, rbga, rbgb, rbgh, false, false, false, use_scc, fsrc, fconst, m0);
        vector<char> mod;
        int ans = sr.unsat_dp ? 0 : solve_cnf(E, timeout_s, solver, mod);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("%s %s vars=%d cls=%zu cells=%lld->%lld pairs=%lld dp=%d time=%.2fs",
               mode == "comoving" ? "COMOVING" : (mode == "corridor" ? "CORRIDOR" : "TWOSIDED"),
               ans == 1 ? "SAT" : (ans == 0 ? "UNSAT" : (ans == -2 ? "WRITTEN" : "TIMEOUT")),
               E.nv, E.cls.size(), sr.free_cells_before, sr.free_cells_after, sr.bnd_pairs_forb, sr.dp_iters, dt);
        if (ans == 1) { printf(" J="); for (int c = Z; c < Z + W; c++) printf("%d%s", decode_oh(sr.X[0][c], mod), c + 1 < Z + W ? "," : ""); }
        printf("\n"); return 0;
    }
    return 1;
}

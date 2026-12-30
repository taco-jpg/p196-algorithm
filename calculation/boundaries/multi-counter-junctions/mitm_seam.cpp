// All-Period Meet-in-the-Middle Two-Band Seam Finder & Prover:
//   Rec_R(W0, alpha, K_R)  JOIN  Rec_L(W1, alpha, K_L)
//
// For ANY fixed velocity mask alpha (e.g. "0" for stationary v=0, or "10001000" for v=2/8),
// finds ALL periodic (arbitrary period N >= 1!) two-band junctions W0 | J(L) | W1 of width L <= Lmax
// (or PROVES NONE EXIST for ALL periods N >= 1 and ALL L <= Lmax!).
//
// Supports batch mode: computes Rec_R(W0) ONCE, then sweeps a list of right bands W1 from a file or CLI!
//
// Compile: g++ -O3 -std=c++17 mitm_seam.cpp -o /tmp/mitm_seam
#include <bits/stdc++.h>
using namespace std;

struct Band {
    int B, m, T, r9;
    vector<int> g;
    vector<vector<int>> rows, cs, ds, dls, dhs;
};

static inline int modp(int a, int m) { int r = a % m; return r < 0 ? r + m : r; }

static Band build_band(int B, const vector<int>& W, const vector<int>& g) {
    Band bd;
    bd.B = B; bd.m = W.size(); bd.T = g.size(); bd.g = g;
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

struct FlatMap128 {
    vector<unsigned __int128> keys;
    vector<int32_t> vals;
    uint64_t mask = 0;
    void init(size_t n) {
        size_t cap = 16;
        while (cap < n * 2) cap <<= 1;
        keys.assign(cap, ~(unsigned __int128)0);
        vals.assign(cap, -1);
        mask = cap - 1;
    }
    static inline uint64_t h64(unsigned __int128 x) {
        uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
        uint64_t h = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27; h *= 0x94d049bb133111ebULL;
        return h ^ (h >> 31);
    }
    inline void insert(unsigned __int128 k, int32_t v) {
        uint64_t i = h64(k) & mask;
        while (keys[i] != ~(unsigned __int128)0) i = (i + 1) & mask;
        keys[i] = k; vals[i] = v;
    }
    inline int32_t find(unsigned __int128 k) const {
        uint64_t i = h64(k) & mask;
        while (true) {
            unsigned __int128 ki = keys[i];
            if (ki == k) return vals[i];
            if (ki == ~(unsigned __int128)0) return -1;
            i = (i + 1) & mask;
        }
    }
};

static vector<int> tarjan_csr(int n, const vector<uint32_t>& head, const vector<uint32_t>& edges) {
    vector<int> idx(n, -1), low(n, 0), comp(n, -1);
    vector<uint8_t> onst(n, 0);
    vector<int> st; st.reserve(n / 4 + 16);
    vector<pair<int, uint32_t>> work; work.reserve(1024);
    int timer = 0, num_sccs = 0;
    for (int r = 0; r < n; r++) {
        if (idx[r] != -1) continue;
        work.push_back({r, head[r]});
        idx[r] = low[r] = timer++; st.push_back(r); onst[r] = 1;
        while (!work.empty()) {
            auto& [u, ei] = work.back();
            if (ei < head[u + 1]) {
                int w = (int)edges[ei++];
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
                            if ((int)edges[e] == v) { cyc = true; break; }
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

struct RecTable {
    int K = 0;     // achieved depth
    int bits = 0;
    int P = 0;     // lcm(alpha.size(), bd.T)
    int m = 0;
    // data[p * m + rho] = sorted vector of K-cell windows (in natural left-to-right order [0..K-1]!)
    // For RIGHT side: w[0] is col rho, w[K-1] is col rho + K - 1.
    // For LEFT side:  w[0] is col rho - K, w[K-1] is col rho - 1. (We reverse iter_relax's internal order at the end!)
    vector<vector<unsigned __int128>> data;
    long long total_states = 0;
};

static RecTable compute_rec(const string& side, const Band& bd, const vector<int>& alpha_in,
                            int Kmax, long long cap_states, int tau_shift = 0) {
    int B = bd.B, M = 2 * B - 1, m = bd.m, T = bd.T;
    int P = std::lcm((int)alpha_in.size(), T);
    vector<int> alpha(P);
    int Q = 0;
    for (int p = 0; p < P; p++) { alpha[p] = alpha_in[p % alpha_in.size()]; Q += alpha[p]; }
    int bits = 0; while ((1 << bits) < M) bits++;
    assert(Kmax * bits <= 126);
    unsigned __int128 cell_mask = (((unsigned __int128)1) << bits) - 1;
    int LP = bd.r9 + 2;

    int G = (Q == 0) ? m : std::gcd(Q, m);
    int Lorb = P * (m / G);

    RecTable rt;
    rt.bits = bits; rt.P = P; rt.m = m;
    rt.data.assign(P * m, {});

    vector<vector<int>> orb_p(G, vector<int>(Lorb)), orb_rho(G, vector<int>(Lorb));
    for (int orb = 0; orb < G; orb++) {
        int cur_r = orb;
        for (int l = 0; l < Lorb; l++) {
            orb_p[orb][l] = l % P;
            orb_rho[orb][l] = cur_r;
            cur_r = modp(cur_r + alpha[l % P], m);
        }
        assert(cur_r == orb);
    }

    vector<vector<vector<unsigned __int128>>> rec(G, vector<vector<unsigned __int128>>(Lorb));
    for (int orb = 0; orb < G; orb++)
        for (int l = 0; l < Lorb; l++) rec[orb][l].push_back(0);

    int achieved_K = 0;
    for (int K = 1; K <= Kmax; K++) {
        long long max_orb_cand = 0;
        for (int orb = 0; orb < G; orb++) {
            long long c = 0;
            for (int l = 0; l < Lorb; l++) c += (long long)rec[orb][l].size() * M;
            if (c > max_orb_cand) max_orb_cand = c;
        }
        if (max_orb_cand > cap_states) break;

        vector<vector<vector<unsigned __int128>>> next_rec(G, vector<vector<unsigned __int128>>(Lorb));
        int shift = (K - 1) * bits;
        int Ltot = LP + K;
        vector<int> Sin(Ltot), dl(Ltot), dh(Ltot), Sout(Ltot);
        uint32_t local_e[128];

        for (int orb = 0; orb < G; orb++) {
            long long total_cand = 0;
            for (int l = 0; l < Lorb; l++) total_cand += (long long)rec[orb][l].size() * M;
            if (total_cand == 0) continue;
            int N = (int)total_cand;

            vector<FlatMap128> id_of(Lorb);
            vector<int32_t> node_l(N);
            vector<unsigned __int128> node_w(N);
            int cur_id = 0;
            for (int l = 0; l < Lorb; l++) {
                id_of[l].init(rec[orb][l].size() * M + 4);
                for (unsigned __int128 prev : rec[orb][l]) {
                    for (int f = 0; f < M; f++) {
                        unsigned __int128 w = prev | ((unsigned __int128)f << shift);
                        id_of[l].insert(w, cur_id);
                        node_l[cur_id] = l;
                        node_w[cur_id] = w;
                        cur_id++;
                    }
                }
            }

            vector<uint32_t> head(N + 1, 0), edges;
            edges.reserve((size_t)N * 2);
            for (int u = 0; u < N; u++) {
                head[u] = (uint32_t)edges.size();
                int l = node_l[u], nl = (l + 1) % Lorb;
                int p = orb_p[orb][l], t = (p + tau_shift) % T, nt = (t + 1) % T;
                int rho = orb_rho[orb][l], a = alpha[p];
                unsigned __int128 w = node_w[u];
                int ne = 0;

                if (side == "right") {
                    for (int i = 0; i < LP; i++) Sin[i] = bd.rows[t][modp(rho - LP + i, m)];
                    for (int i = 0; i < K; i++) Sin[LP + i] = (int)((w >> (i * bits)) & cell_mask);
                    int c = bd.cs[t][modp(rho - LP, m)];
                    for (int i = 0; i < Ltot; i++) { int z = Sin[i] + c; dl[i] = z % B; c = z / B; }
                    int dh_m1 = bd.dhs[t][modp(rho - LP - 1, m)];
                    for (int d_right = 0; d_right <= 1; d_right++) {
                        int d = d_right;
                        for (int i = Ltot - 1; i >= 0; i--) { int z = Sin[i] + d; dh[i] = z % B; d = z / B; }
                        if (bd.g[t] == 0) { for (int i = 0; i < Ltot; i++) Sout[i] = dl[i] + dh[i]; }
                        else { Sout[0] = dl[0] + dh_m1; for (int i = 1; i < Ltot; i++) Sout[i] = dl[i] + dh[i - 1]; }
                        bool ok = true;
                        for (int i = 0; i < LP + a; i++) {
                            if (Sout[i] != bd.rows[nt][modp(rho - LP + i, m)]) { ok = false; break; }
                        }
                        if (!ok) continue;
                        if (a == 0) {
                            unsigned __int128 nw = 0;
                            for (int i = 0; i < K; i++) nw |= ((unsigned __int128)Sout[LP + i] << (i * bits));
                            int32_t v = id_of[nl].find(nw);
                            if (v >= 0) local_e[ne++] = (uint32_t)v;
                        } else {
                            unsigned __int128 base_nw = 0;
                            for (int i = 0; i < K - 1; i++) base_nw |= ((unsigned __int128)Sout[LP + 1 + i] << (i * bits));
                            for (int f = 0; f < M; f++) {
                                unsigned __int128 nw = base_nw | ((unsigned __int128)f << shift);
                                int32_t v = id_of[nl].find(nw);
                                if (v >= 0) local_e[ne++] = (uint32_t)v;
                            }
                        }
                    }
                } else {
                    for (int i = 0; i < K; i++) Sin[K - 1 - i] = (int)((w >> (i * bits)) & cell_mask);
                    for (int i = 0; i < LP; i++) Sin[K + i] = bd.rows[t][modp(rho + i, m)];
                    int d = bd.ds[t][modp(rho + LP - 1, m)];
                    for (int i = Ltot - 1; i >= 0; i--) { int z = Sin[i] + d; dh[i] = z % B; d = z / B; }
                    for (int c_left = 0; c_left <= 1; c_left++) {
                        int c = c_left;
                        for (int i = 0; i < Ltot; i++) { int z = Sin[i] + c; dl[i] = z % B; c = z / B; }
                        int dh_hi = (bd.g[t] == 0) ? 0 : (B - 1);
                        for (int dh_m1 = 0; dh_m1 <= dh_hi; dh_m1++) {
                            if (bd.g[t] == 0) { for (int i = 0; i < Ltot; i++) Sout[i] = dl[i] + dh[i]; }
                            else { Sout[0] = dl[0] + dh_m1; for (int i = 1; i < Ltot; i++) Sout[i] = dl[i] + dh[i - 1]; }
                            bool ok = true;
                            for (int i = a; i < LP; i++) {
                                if (Sout[K + i] != bd.rows[nt][modp(rho + i, m)]) { ok = false; break; }
                            }
                            if (!ok) continue;
                            if (a == 0) {
                                unsigned __int128 nw = 0;
                                for (int i = 0; i < K; i++) nw |= ((unsigned __int128)Sout[K - 1 - i] << (i * bits));
                                int32_t v = id_of[nl].find(nw);
                                if (v >= 0) local_e[ne++] = (uint32_t)v;
                            } else {
                                unsigned __int128 nw = 0;
                                for (int i = 0; i < K; i++) nw |= ((unsigned __int128)Sout[K - i] << (i * bits));
                                int32_t v = id_of[nl].find(nw);
                                if (v >= 0) local_e[ne++] = (uint32_t)v;
                            }
                        }
                    }
                }
                if (ne > 1) {
                    sort(local_e, local_e + ne);
                    ne = (int)(unique(local_e, local_e + ne) - local_e);
                }
                for (int i = 0; i < ne; i++) edges.push_back(local_e[i]);
            }
            head[N] = (uint32_t)edges.size();
            auto comp = tarjan_csr(N, head, edges);
            for (int u = 0; u < N; u++) {
                if (comp[u] >= 0) next_rec[orb][node_l[u]].push_back(node_w[u]);
            }
        }
        rec = move(next_rec);
        achieved_K = K;
    }

    rt.K = achieved_K;
    for (int orb = 0; orb < G; orb++) {
        for (int l = 0; l < Lorb; l++) {
            int p = orb_p[orb][l], rho = orb_rho[orb][l];
            auto& dst = rt.data[p * m + rho];
            for (unsigned __int128 w : rec[orb][l]) {
                if (side == "right") {
                    dst.push_back(w);
                } else {
                    unsigned __int128 rw = 0;
                    for (int i = 0; i < achieved_K; i++) {
                        unsigned __int128 c = (w >> ((achieved_K - 1 - i) * bits)) & cell_mask;
                        rw |= (c << (i * bits));
                    }
                    dst.push_back(rw);
                }
            }
        }
    }
    for (auto& vec : rt.data) {
        sort(vec.begin(), vec.end());
        vec.erase(unique(vec.begin(), vec.end()), vec.end());
        rt.total_states += vec.size();
    }
    return rt;
}

static vector<int> parse_csv(const string& s) {
    vector<int> out; stringstream ss(s); string tok;
    while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
    return out;
}

struct HitInfo {
    int L, tau, r0, r1, period;
    bool trivial;
    vector<int> J0;
};

static void search_pair(const string& tag, const Band& bd0, const RecTable& rtR,
                        const Band& bd1, const vector<int>& alpha_in,
                        int K_L, long long rec_cap, int Lmax, long long join_cap) {
    int B = bd0.B;
    assert(B == bd1.B);
    int bits = rtR.bits;
    int K_R = rtR.K;
    int m0 = bd0.m, m1 = bd1.m, T0 = bd0.T, T1 = bd1.T;
    int Pa = alpha_in.size();
    int Ptot = std::lcm(Pa, std::lcm(T0, T1));
    vector<int> alpha(Ptot);
    int Qtot = 0;
    for (int p = 0; p < Ptot; p++) { alpha[p] = alpha_in[p % Pa]; Qtot += alpha[p]; }
    int LP = bd0.r9 + 2, RP = bd1.r9 + 2;
    unsigned __int128 cell_mask = (((unsigned __int128)1) << bits) - 1;

    int gT = std::gcd(T0, T1);
    vector<int> valid_taus;
    for (int tau = 0; tau < gT; tau++) {
        bool ok = true;
        for (int t = 0; t < Ptot; t++) {
            if (bd0.g[t % T0] != bd1.g[(t + tau) % T1]) { ok = false; break; }
        }
        if (ok) valid_taus.push_back(tau);
    }

    // For Qtot == 0, compute Rec_L once (tau-independent)! For Qtot > 0, compute per tau.
    RecTable rtL_stat;
    if (Qtot == 0) rtL_stat = compute_rec("left", bd1, alpha_in, K_L, rec_cap, 0);

    int hits_nontriv = 0, hits_triv = 0, skipped_cap = 0;
    int min_KL = K_L;
    vector<HitInfo> sample_hits;

    struct PhaseStep { int p, r0, r1; };
    vector<vector<PhaseStep>> orbits;
    {
        vector<uint8_t> vis(Ptot * m0 * m1, 0);
        for (int r0_0 = 0; r0_0 < m0; r0_0++) {
            for (int r1_0 = 0; r1_0 < m1; r1_0++) {
                int id0 = (0 * m0 + r0_0) * m1 + r1_0;
                if (vis[id0]) continue;
                vector<PhaseStep> orb;
                int p = 0, r0 = r0_0, r1 = r1_0;
                while (true) {
                    int id = (p * m0 + r0) * m1 + r1;
                    if (vis[id]) break;
                    vis[id] = 1;
                    orb.push_back({p, r0, r1});
                    int a = alpha[p];
                    p = (p + 1) % Ptot;
                    r0 = modp(r0 + a, m0);
                    r1 = modp(r1 + a, m1);
                }
                orbits.push_back(move(orb));
            }
        }
    }

    int eff_Lmax_all = Lmax;
    for (int tau : valid_taus) {
        RecTable rtL_mov;
        if (Qtot > 0) rtL_mov = compute_rec("left", bd1, alpha_in, K_L, rec_cap, tau);
        const RecTable& rtL = (Qtot == 0) ? rtL_stat : rtL_mov;
        int cur_KL = rtL.K;
        min_KL = min(min_KL, cur_KL);
        int eff_Lmax = min(Lmax, K_R + cur_KL);
        eff_Lmax_all = min(eff_Lmax_all, eff_Lmax);
        assert(eff_Lmax * bits <= 126);

        for (int L = 0; L <= eff_Lmax; L++) {
            int ov_lo = max(0, L - cur_KL);
            int ov_hi = min(L, K_R);
            int ov_len = ov_hi - ov_lo;
            unsigned __int128 ov_mask = (ov_len == 0) ? (unsigned __int128)0 : ((((unsigned __int128)1) << (ov_len * bits)) - 1);
            int suf_R = max(0, K_R - L);
            int pre_L = max(0, cur_KL - L);
            unsigned __int128 suf_R_mask = (suf_R == 0) ? 0 : ((((unsigned __int128)1) << (suf_R * bits)) - 1);
            unsigned __int128 pre_L_mask = (pre_L == 0) ? 0 : ((((unsigned __int128)1) << (pre_L * bits)) - 1);
            int u_keep = min(L, K_R);
            unsigned __int128 u_keep_mask = (u_keep == 0) ? 0 : ((((unsigned __int128)1) << (u_keep * bits)) - 1);
            int v_extra_off = ov_hi - (L - cur_KL);

            int Ltot = LP + L + RP;
            vector<int> Sin(Ltot), dl(Ltot), dh(Ltot), Sout(Ltot);

            for (const auto& orb : orbits) {
                int Lorb = orb.size();
                vector<vector<unsigned __int128>> cand(Lorb);
                bool empty_phase = false;
                bool cap_hit = false;
                long long sum_cand = 0;

                for (int l = 0; l < Lorb; l++) {
                    int p = orb[l].p, r0 = orb[l].r0, r1 = orb[l].r1;
                    int pR = p % rtR.P;
                    int pL = (Qtot == 0) ? ((p + tau) % rtL.P) : (p % rtL.P);
                    int t0 = p % T0, t1 = (p + tau) % T1;
                    const auto& vecR = rtR.data[pR * m0 + r0];
                    const auto& vecL = rtL.data[pL * m1 + r1];
                    if (vecR.empty() || vecL.empty()) { empty_phase = true; break; }

                    unsigned __int128 exp_W1 = 0;
                    for (int i = 0; i < suf_R; i++) exp_W1 |= ((unsigned __int128)bd1.rows[t1][modp(r1 + i, m1)] << (i * bits));
                    unsigned __int128 exp_W0 = 0;
                    for (int i = 0; i < pre_L; i++) exp_W0 |= ((unsigned __int128)bd0.rows[t0][modp(r0 - pre_L + i, m0)] << (i * bits));

                    vector<unsigned __int128> fR, fL;
                    for (unsigned __int128 u : vecR) {
                        if (suf_R == 0 || ((u >> (L * bits)) & suf_R_mask) == exp_W1) fR.push_back(u);
                    }
                    if (fR.empty()) { empty_phase = true; break; }
                    for (unsigned __int128 v : vecL) {
                        if (pre_L == 0 || (v & pre_L_mask) == exp_W0) fL.push_back(v);
                    }
                    if (fL.empty()) { empty_phase = true; break; }

                    if (L <= K_R && L <= cur_KL) {
                        vector<unsigned __int128> jL; jL.reserve(fL.size());
                        for (unsigned __int128 v : fL) jL.push_back((v >> (pre_L * bits)) & u_keep_mask);
                        sort(jL.begin(), jL.end());
                        jL.erase(unique(jL.begin(), jL.end()), jL.end());
                        for (unsigned __int128 u : fR) {
                            unsigned __int128 j = u & u_keep_mask;
                            if (binary_search(jL.begin(), jL.end(), j)) cand[l].push_back(j);
                        }
                    } else {
                        int v_ov_shift = (ov_lo - (L - cur_KL)) * bits;
                        int u_ov_shift = ov_lo * bits;
                        vector<pair<unsigned __int128, unsigned __int128>> kvL;
                        kvL.reserve(fL.size());
                        for (unsigned __int128 v : fL) {
                            unsigned __int128 key = (ov_len == 0) ? 0 : ((v >> v_ov_shift) & ov_mask);
                            unsigned __int128 tail = (L > K_R) ? (v >> (v_extra_off * bits)) : 0;
                            kvL.push_back({key, tail});
                        }
                        sort(kvL.begin(), kvL.end());
                        kvL.erase(unique(kvL.begin(), kvL.end()), kvL.end());

                        for (unsigned __int128 u : fR) {
                            unsigned __int128 key = (ov_len == 0) ? 0 : ((u >> u_ov_shift) & ov_mask);
                            unsigned __int128 head_j = u & u_keep_mask;
                            auto it = lower_bound(kvL.begin(), kvL.end(), make_pair(key, (unsigned __int128)0));
                            while (it != kvL.end() && it->first == key) {
                                unsigned __int128 j = (L > K_R) ? (head_j | (it->second << (K_R * bits))) : head_j;
                                cand[l].push_back(j);
                                if (++sum_cand > join_cap) { cap_hit = true; break; }
                                ++it;
                            }
                            if (cap_hit) break;
                        }
                    }
                    if (cap_hit) break;
                    if (cand[l].empty()) { empty_phase = true; break; }
                    sort(cand[l].begin(), cand[l].end());
                    cand[l].erase(unique(cand[l].begin(), cand[l].end()), cand[l].end());
                }
                if (empty_phase) continue;
                if (cap_hit) { skipped_cap++; continue; }

                int N = 0;
                vector<int> off(Lorb + 1, 0);
                for (int l = 0; l < Lorb; l++) { off[l] = N; N += cand[l].size(); }
                off[Lorb] = N;

                vector<FlatMap128> idx_of(Lorb);
                for (int l = 0; l < Lorb; l++) {
                    idx_of[l].init(cand[l].size() + 4);
                    for (size_t i = 0; i < cand[l].size(); i++) idx_of[l].insert(cand[l][i], off[l] + (int)i);
                }

                vector<int> nxt(N, -1);
                for (int l = 0; l < Lorb; l++) {
                    int nl = (l + 1) % Lorb;
                    int p = orb[l].p, r0 = orb[l].r0, r1 = orb[l].r1;
                    int t0 = p % T0, nt0 = (t0 + 1) % T0;
                    int t1 = (p + tau) % T1, nt1 = (t1 + 1) % T1;
                    int a = alpha[p];
                    int g = bd0.g[t0];

                    for (int i = 0; i < LP; i++) Sin[i] = bd0.rows[t0][modp(r0 - LP + i, m0)];
                    for (int i = 0; i < RP; i++) Sin[LP + L + i] = bd1.rows[t1][modp(r1 + i, m1)];
                    int c_in = bd0.cs[t0][modp(r0 - LP, m0)];
                    int d_in = bd1.ds[t1][modp(r1 + RP - 1, m1)];
                    int dh_m1 = bd0.dhs[t0][modp(r0 - LP - 1, m0)];

                    for (size_t k = 0; k < cand[l].size(); k++) {
                        unsigned __int128 jw = cand[l][k];
                        for (int i = 0; i < L; i++) Sin[LP + i] = (int)((jw >> (i * bits)) & cell_mask);
                        int c = c_in;
                        for (int i = 0; i < Ltot; i++) { int z = Sin[i] + c; dl[i] = z % B; c = z / B; }
                        int d = d_in;
                        for (int i = Ltot - 1; i >= 0; i--) { int z = Sin[i] + d; dh[i] = z % B; d = z / B; }
                        if (g == 0) {
                            for (int i = 0; i < Ltot; i++) Sout[i] = dl[i] + dh[i];
                        } else {
                            Sout[0] = dl[0] + dh_m1;
                            for (int i = 1; i < Ltot; i++) Sout[i] = dl[i] + dh[i - 1];
                        }
                        bool ok = true;
                        for (int i = 0; i < LP + a; i++) {
                            if (Sout[i] != bd0.rows[nt0][modp(r0 - LP + i, m0)]) { ok = false; break; }
                        }
                        if (!ok) continue;
                        for (int i = a; i < RP; i++) {
                            if (Sout[LP + L + i] != bd1.rows[nt1][modp(r1 + i, m1)]) { ok = false; break; }
                        }
                        if (!ok) continue;
                        unsigned __int128 njw = 0;
                        for (int i = 0; i < L; i++) njw |= ((unsigned __int128)Sout[LP + a + i] << (i * bits));
                        int v = idx_of[nl].find(njw);
                        if (v >= 0) nxt[off[l] + (int)k] = v;
                    }
                }

                vector<uint8_t> state(N, 0);
                for (int u0 = 0; u0 < N; u0++) {
                    if (state[u0] != 0) continue;
                    int cur = u0;
                    vector<int> path;
                    while (cur >= 0 && state[cur] == 0) {
                        state[cur] = 1;
                        path.push_back(cur);
                        cur = nxt[cur];
                    }
                    if (cur >= 0 && state[cur] == 1) {
                        int cyc_len = 0;
                        int x = cur;
                        bool is_triv = true;
                        do {
                            int l = (int)(upper_bound(off.begin(), off.end(), x) - off.begin()) - 1;
                            unsigned __int128 jw = cand[l][x - off[l]];
                            int p = orb[l].p, r0 = orb[l].r0, t0 = p % T0;
                            for (int i = 0; i < L; i++) {
                                int cell = (int)((jw >> (i * bits)) & cell_mask);
                                if (cell != bd0.rows[t0][modp(r0 + i, m0)]) is_triv = false;
                            }
                            if (is_triv) {
                                int r1 = orb[l].r1, t1 = (p + tau) % T1;
                                for (int i = 0; i < max(m0, m1); i++) {
                                    if (bd1.rows[t1][modp(r1 + i, m1)] != bd0.rows[t0][modp(r0 + L + i, m0)]) {
                                        is_triv = false; break;
                                    }
                                }
                            }
                            x = nxt[x];
                            cyc_len++;
                        } while (x != cur);

                        if (is_triv) hits_triv++;
                        else {
                            hits_nontriv++;
                            if (sample_hits.size() < 8) {
                                int l0 = (int)(upper_bound(off.begin(), off.end(), cur) - off.begin()) - 1;
                                unsigned __int128 jw0 = cand[l0][cur - off[l0]];
                                vector<int> Jv(L);
                                for (int i = 0; i < L; i++) Jv[i] = (int)((jw0 >> (i * bits)) & cell_mask);
                                sample_hits.push_back({L, tau, orb[l0].r0, orb[l0].r1, cyc_len, false, Jv});
                            }
                        }
                    }
                    for (int z : path) state[z] = 2;
                }
            }
        }
    }

    printf("MITM %-28s K=(%d,%d) L<=%d | NONTRIV=%d TRIV=%d SKIP_CAP=%d",
           tag.c_str(), K_R, min_KL, eff_Lmax_all, hits_nontriv, hits_triv, skipped_cap);
    if (hits_nontriv == 0 && skipped_cap == 0) printf(" *** PROVED_NONE_ALL_PERIODS(L<=%d)! ***", eff_Lmax_all);
    else if (hits_nontriv > 0) printf(" *** FOUND_%d_NONTRIV_SEAMS! ***", hits_nontriv);
    printf("\n");
    for (const auto& h : sample_hits) {
        printf("    HIT: L=%d tau=%d r0=%d r1=%d period=%d J0=[", h.L, h.tau, h.r0, h.r1, h.period);
        for (size_t i = 0; i < h.J0.size(); i++) printf("%s%d", i ? "," : "", h.J0[i]);
        printf("]\n");
    }
    fflush(stdout);
}

int main(int argc, char** argv) {
    if (argc < 9) {
        fprintf(stderr, "Usage: %s BASE W0_CSV CLK0 ALPHA K_R K_L LMAX CAP [SINGLE: W1_CSV CLK1 TAG | BATCH: @FILE]\n", argv[0]);
        return 1;
    }
    int B = atoi(argv[1]);
    vector<int> W0 = parse_csv(argv[2]);
    string clk0 = argv[3], alp_s = argv[4];
    int K_R = atoi(argv[5]), K_L = atoi(argv[6]), Lmax = atoi(argv[7]);
    long long cap = atoll(argv[8]);
    vector<int> g0(clk0.size()), alpha(alp_s.size());
    for (size_t i = 0; i < clk0.size(); i++) g0[i] = clk0[i] - '0';
    for (size_t i = 0; i < alp_s.size(); i++) alpha[i] = alp_s[i] - '0';

    Band bd0 = build_band(B, W0, g0);
    auto t0 = chrono::steady_clock::now();
    RecTable rtR = compute_rec("right", bd0, alpha, K_R, cap, 0);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("# Computed Rec_R(W0, B=%d, m0=%d, T0=%d, alpha=%s): achieved K_R=%d, states=%lld (%.2fs)\n",
           B, bd0.m, bd0.T, alp_s.c_str(), rtR.K, rtR.total_states, dt);
    fflush(stdout);

    if (argc == 10 && argv[9][0] == '@') {
        ifstream fin(argv[9] + 1);
        assert(fin.good());
        string line;
        while (getline(fin, line)) {
            if (line.empty() || line[0] == '#') continue;
            stringstream ss(line);
            string tag, w1s, clk1;
            ss >> tag >> w1s >> clk1;
            if (tag.empty()) continue;
            vector<int> W1 = parse_csv(w1s);
            vector<int> g1(clk1.size());
            for (size_t i = 0; i < clk1.size(); i++) g1[i] = clk1[i] - '0';
            Band bd1 = build_band(B, W1, g1);
            search_pair(tag, bd0, rtR, bd1, alpha, K_L, cap, Lmax, 2000000LL);
        }
    } else if (argc >= 12) {
        vector<int> W1 = parse_csv(argv[9]);
        string clk1 = argv[10], tag = argv[11];
        vector<int> g1(clk1.size());
        for (size_t i = 0; i < clk1.size(); i++) g1[i] = clk1[i] - '0';
        Band bd1 = build_band(B, W1, g1);
        search_pair(tag, bd0, rtR, bd1, alpha, K_L, cap, Lmax, 2000000LL);
    }
    return 0;
}

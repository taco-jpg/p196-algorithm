// Ultra-compact 1-bit g1-cooldown automaton for W0 (clock 1000, v <= 1/8):
// Only 72 phases (t in 0..3, j in 0..8, skip in 0..1)!
// Sound for ALL 0 < D/N <= 1/8 (4 | N): place D ones on g=1 steps at distance >= 8 (skip >= 1 g=1 step).
#include <bits/stdc++.h>
using namespace std;
static inline int mod_pos(int a, int m) { return ((a % m) + m) % m; }
int main() {
    ifstream f("calculation/decimal_frontier/periodic-centres/left-periodic-tail-exclusions/lat/1000_d12_scc0_len9_0.txt");
    int b, d, Lh, m; f >> b >> d >> Lh >> m;
    vector<int> g(d); for (int t = 0; t < d; t++) f >> g[t];
    int tmp; for (int t = 0; t < d; t++) for (int c = 0; c < Lh; c++) f >> tmp;
    vector<vector<int>> L(d, vector<int>(m)), al(d, vector<int>(m)), be(d, vector<int>(m));
    for (int t = 0; t < d; t++) for (int j = 0; j < m; j++) f >> L[t][j];
    for (int t = 0; t < d; t++) {
        int st = 0; while (L[t][st] == b - 1) st++;
        int a = L[t][st] >= b;
        for (int k = 1; k < m; k++) { int i = (st + k) % m; al[t][i] = a; a = (L[t][i] + a >= b); }
        al[t][st] = a;
        int h = L[t][st] >= b; be[t][st] = h;
        for (int k = 1; k < m; k++) { int i = mod_pos(st - k, m); h = (L[t][i] + h >= b); be[t][i] = h; }
    }
    int NL = 2 * b - 1, Ts = 4, Js = 6;
    // ph = (t * m + j) * 2 + skip  (72 phases total!)
    vector<uint64_t> states;
    for (int t = 0; t < Ts; t++) for (int j = 0; j < m; j++) for (int sk = 0; sk < 2; sk++)
        for (int w0 = 0; w0 < NL; w0++) states.push_back(((uint64_t)((t*m + j)*2 + sk) << 44) | w0);
    sort(states.begin(), states.end());

    for (int K = 1; K <= 8; K++) {
        auto t0 = chrono::steady_clock::now();
        int N = states.size();
        vector<uint64_t> pw(K + 1, 1); for (int i = 1; i <= K; i++) pw[i] = pw[i - 1] * NL;
        // dh=1 ONLY enters t=1, skip=1!
        vector<uint64_t> pkeys;
        if (K > 1) {
            for (uint64_t s : states) {
                int ph = s >> 44;
                if ((ph % 2) == 1 && (ph / 2) / m == 1)
                    pkeys.push_back(((uint64_t)ph << 44) | ((s & ((1ULL<<44)-1)) % pw[K-1]));
            }
            sort(pkeys.begin(), pkeys.end()); pkeys.erase(unique(pkeys.begin(), pkeys.end()), pkeys.end());
        } else {
            for (int j = 0; j < m; j++) pkeys.push_back((uint64_t)((1*m + j)*2 + 1) << 44);
            sort(pkeys.begin(), pkeys.end());
        }
        int Ntot = N + pkeys.size();
        auto find_real = [&](uint64_t key) -> int { auto it = lower_bound(states.begin(), states.end(), key); return (it != states.end() && *it == key) ? (int)(it - states.begin()) : -1; };
        auto find_pref = [&](uint64_t key) -> int { auto it = lower_bound(pkeys.begin(), pkeys.end(), key); return (it != pkeys.end() && *it == key) ? N + (int)(it - pkeys.begin()) : -1; };
        struct RawE { int u, v; uint8_t pos; };
        vector<RawE> elist; elist.reserve((size_t)N * 3);
        for (int i = 0; i < N; i++) {
            int ph = states[i] >> 44;
            if ((ph % 2) == 1 && (ph / 2) / m == 1) {
                uint64_t pk = (K == 1) ? ((uint64_t)ph << 44) : (((uint64_t)ph << 44) | ((states[i] & ((1ULL<<44)-1)) % pw[K-1]));
                int hid = find_pref(pk); if (hid != -1) elist.push_back({hid, i, 0});
            }
        }
        vector<uint8_t> is_acc(N, 0);
        int w[16], lo[16], hi[16], y[16];
        for (int i = 0; i < N; i++) {
            int ph = states[i] >> 44; uint64_t wc = states[i] & ((1ULL<<44)-1);
            int sk = ph % 2, tj = ph / 2, t = tj / m, j = tj % m, gt = g[t];
            bool wrap = (t + 1 == Ts); int nt = wrap ? 0 : t + 1, jsh = wrap ? Js : 0, ntd = (t + 1) % d;
            uint64_t tmpc = wc; for (int c = 0; c < K; c++) { w[c] = tmpc % NL; tmpc /= NL; }
            if (w[0] != L[t][j]) is_acc[i] = 1;
            int a = al[t][j]; for (int c = 0; c < K; c++) { int v = w[c] + a; lo[c] = v % b; a = v / b; }
            int bexp = be[t][j], Lm1 = L[t][mod_pos(j - 1, m)];
            for (int bK = 0; bK <= 1; bK++) {
                int bv = bK; for (int c = K - 1; c >= 0; c--) { int v = w[c] + bv; hi[c] = v % b; bv = v / b; }
                if (bv != bexp && !(gt == 1 && Lm1 != b - 1)) continue;
                int him1 = (Lm1 + bv) % b;
                for (int c = 0; c < K; c++) y[c] = lo[c] + (gt == 0 ? hi[c] : (c == 0 ? him1 : hi[c - 1]));
                // dh=0: if t==0 (g==1), nsk=0; else nsk=sk!
                {
                    int nsk = (t == 0) ? 0 : sk;
                    int nj = mod_pos(j - jsh, m);
                    uint64_t ny = 0, p = 1; for (int c = 0; c < K; c++) { ny += y[c] * p; p *= NL; }
                    int to = find_real(((uint64_t)((nt*m + nj)*2 + nsk) << 44) | ny);
                    if (to != -1) elist.push_back({i, to, 0});
                }
                // dh=1: ONLY at t==0 and sk==0! Goes to nt=1, nj=(j+1)%m, nsk=1!
                if (t == 0 && sk == 0 && y[0] == L[ntd][j]) {
                    int nj = (j + 1) % m;
                    uint64_t ny = 0, p = 1; for (int c = 1; c < K; c++) { ny += y[c] * p; p *= NL; }
                    uint64_t pk = (K == 1) ? ((uint64_t)((1*m + nj)*2 + 1) << 44) : (((uint64_t)((1*m + nj)*2 + 1) << 44) | ny);
                    int hid = find_pref(pk);
                    if (hid != -1) elist.push_back({i, hid, 1});
                }
            }
        }
        pkeys.clear();
        vector<int> head(Ntot + 1, 0); for (auto& e : elist) head[e.u + 1]++;
        for (int u = 0; u < Ntot; u++) head[u + 1] += head[u];
        vector<int> to_a(elist.size()); vector<uint8_t> pos_a(elist.size());
        vector<int> curp = head;
        for (auto& e : elist) { int p = curp[e.u]++; to_a[p] = e.v; pos_a[p] = e.pos; }
        elist.clear();
        vector<int> idx(Ntot, -1), low(Ntot, 0), cid(Ntot, -1), st; vector<uint8_t> onst(Ntot, 0);
        int timer = 0, nc = 0; vector<pair<int, int>> work;
        for (int r = 0; r < Ntot; r++) {
            if (idx[r] != -1) continue;
            work.push_back({r, head[r]});
            while (!work.empty()) {
                int v = work.back().first, pi = work.back().second;
                if (pi == head[v] && idx[v] == -1) { idx[v] = low[v] = timer++; st.push_back(v); onst[v] = 1; }
                bool rec = false;
                while (pi < head[v + 1]) {
                    int u = to_a[pi++];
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
        vector<uint8_t> ha(nc, 0), hp(nc, 0);
        for (int u = 0; u < N; u++) {
            int c = cid[u]; if (is_acc[u]) ha[c] = 1;
            for (int p = head[u]; p < head[u + 1]; p++) if (pos_a[p] && cid[to_a[p]] == c) hp[c] = 1;
        }
        vector<uint64_t> kept; long long nacc = 0;
        for (int i = 0; i < N; i++) if (ha[cid[i]] && hp[cid[i]]) { kept.push_back(states[i]); if (is_acc[i]) nacc++; }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("W0 1-bit g1-cooldown K=%d: cand=%d -> Cyc_acc_pos=%zu (acc=%lld) (%.2fs)\n", K, N, kept.size(), nacc, dt);
        if (kept.empty()) break;
        states.clear(); states.reserve(kept.size() * NL);
        for (uint64_t s : kept) for (int z = 0; z < NL; z++) states.push_back(s + (uint64_t)z * pw[K]);
        sort(states.begin(), states.end());
    }
}

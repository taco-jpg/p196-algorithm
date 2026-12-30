// Exact Top-Anchored (Right-Side Band V) Left-Edge Closure & Cooldown Automaton L_K(V, G)!
// Window = [c_t - K, c_t) directly left of band V on [c_t, +inf).
// Encoding: d_0 = P_t(c_t - 1) [adjacent to V, accepting iff d_0 != V[t][j-1]],
//           d_1 = P_t(c_t - 2), ..., d_{K-1} = P_t(c_t - K) [deepest away from V].
// Lift K -> K+1 appends a new deepest cell d_K = z in 0..NL-1 (wc + z * NL^K).
// Modes:
//   stat    B V_csv clk KMAX [cap=500000]  -> v = 0 (stationary left edge, ALL periods!)
//   cool    B V_csv clk G KMAX [cap=500000] [g1_only=0] -> 0 < v <= 1/(G+1) (ALL moving walls!)
//   vel     B V_csv clk DH_STR KMAX [cap=500000] -> fixed schedule dh (e.g. fold speed!)
#include <bits/stdc++.h>
using namespace std;

static inline int mod_pos(int a, int m) { return ((a % m) + m) % m; }

struct Band {
    int b, s, T, Pclk;
    vector<int> g; // length T
    vector<vector<int>> V, al, be, lo, hi;
};

static Band build_band(int b, const vector<int>& V0, const string& clk_str) {
    Band bd;
    bd.b = b; bd.s = V0.size(); bd.Pclk = clk_str.size();
    vector<int> clk(bd.Pclk);
    for (int i = 0; i < bd.Pclk; i++) clk[i] = clk_str[i] - '0';
    vector<int> cur = V0;
    for (int t = 0; t < 20000; t++) {
        bd.V.push_back(cur);
        int gt = clk[t % bd.Pclk];
        bd.g.push_back(gt);
        int st = -1;
        for (int i = 0; i < bd.s; i++) if (cur[i] != b - 1) { st = i; break; }
        assert(st != -1);
        vector<int> al(bd.s, 0), be(bd.s, 0), lo(bd.s, 0), hi(bd.s, 0), nxt(bd.s, 0);
        int a = (cur[st] >= b) ? 1 : 0;
        for (int k = 1; k < bd.s; k++) { int i = (st + k) % bd.s; al[i] = a; a = (cur[i] + a >= b) ? 1 : 0; }
        al[st] = a;
        int h = (cur[st] >= b) ? 1 : 0; be[st] = h;
        for (int k = 1; k < bd.s; k++) { int i = mod_pos(st - k, bd.s); h = (cur[i] + h >= b) ? 1 : 0; be[i] = h; }
        for (int c = 0; c < bd.s; c++) { lo[c] = (cur[c] + al[c]) % b; hi[c] = (cur[c] + be[(c + 1) % bd.s]) % b; }
        for (int c = 0; c < bd.s; c++) nxt[c] = lo[c] + hi[mod_pos(c - gt, bd.s)];
        bd.al.push_back(move(al)); bd.be.push_back(move(be));
        bd.lo.push_back(move(lo)); bd.hi.push_back(move(hi));
        cur = move(nxt);
        if ((t + 1) % bd.Pclk == 0 && cur == V0) { bd.T = t + 1; break; }
    }
    assert(bd.T > 0);
    return bd;
}

static vector<int> parse_csv(const string& s) {
    vector<int> out; stringstream ss(s); string tok;
    while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
    return out;
}

// Compute transitions from state (t, j, d[0..K-1]) where d[0]=P(c-1), ..., d[K-1]=P(c-K).
// Notice w[i] = d[K-1-i], so:
//   upward carry beta enters d[0] from right (be_V[t][j]), propagates d[0] -> d[1] -> ... -> d[K-1]!
//   downward carry alpha enters d[K-1] from left (free a0 in {0,1}), propagates d[K-1] -> ... -> d[0]!
//   At dh=0:
//     g=0: ny[r] = lo[r] + hi[r] for r=0..K-1.
//     g=1: ny[r] = lo[r] + hi[r+1] for r=0..K-2; ny[K-1] = lo[K-1] + hL (free hL in 0..b-1!).
//     Requirement: y_top == V[nt][j] AND (V[t][j]==b-1 -> a_out == al_V[t][j]).
//   At dh=1:
//     Requirement: (V[t][j]==b-1 -> a_out == al_V[t][j]).
//     New d'[0] = y_top; new d'[r] = ny[r-1] for r=1..K-1 (where ny[r-1] uses lo[r-1] and hi[r-1+g] — wait:
//     for r=1..K-1, r-1 is in 0..K-2, so r-1+g <= K-1! NO free hL needed at all! Completely deterministic!)
static int run_automaton(const Band& bd, const string& mode, int G, const string& dh_str, int Kmax, int cap, bool g1_only, bool quiet) {
    int b = bd.b, s = bd.s, T = bd.T, NL = 2 * b - 1;
    // Determine time/cooldown phase space
    int Ptime = T;
    vector<int> dh;
    if (mode == "vel") {
        Ptime = lcm(T, (int)dh_str.size());
        dh.resize(Ptime);
        for (int t = 0; t < Ptime; t++) dh[t] = dh_str[t % dh_str.size()] - '0';
    }
    int G1 = (mode == "cool") ? (G + 1) : 1;
    bool need_pos = (mode == "cool");

    // Pack key = ((uint64_t)ph << 44) | dcode, ph = (t * s + j) * G1 + cool
    // Check ph limit: Ptime * s * G1 < 2^20 (1M phases max; usually < 5000).
    vector<uint64_t> states;
    for (int t = 0; t < Ptime; t++)
        for (int j = 0; j < s; j++)
            for (int cool = 0; cool < G1; cool++)
                for (int d0 = 0; d0 < NL; d0++) {
                    int ph = (t * s + j) * G1 + cool;
                    states.push_back(((uint64_t)ph << 44) | (uint64_t)d0);
                }
    sort(states.begin(), states.end());

    int dead_K = 0;
    for (int K = 1; K <= Kmax; K++) {
        if ((int)states.size() > cap) {
            if (!quiet) printf("  K=%d: cand=%zu > cap=%d, stopping\n", K, states.size(), cap);
            return -1; // alive / hit cap
        }
        auto t0 = chrono::steady_clock::now();
        int N = states.size();
        vector<uint64_t> pw(K + 1, 1);
        for (int i = 1; i <= K; i++) pw[i] = pw[i - 1] * NL;

        auto find_real = [&](uint64_t key) -> int {
            auto it = lower_bound(states.begin(), states.end(), key);
            return (it != states.end() && *it == key) ? (int)(it - states.begin()) : -1;
        };

        struct RawE { int u, v; uint8_t pos; };
        vector<RawE> elist;
        elist.reserve((size_t)N * 4);
        vector<uint8_t> is_acc(N, 0);

        int d_arr[20], hi_a[20], lo_a[20], ny[20];
        for (int i = 0; i < N; i++) {
            int ph = (int)(states[i] >> 44);
            uint64_t dc = states[i] & ((1ULL << 44) - 1);
            int cool = ph % G1;
            int tj = ph / G1;
            int t = tj / s, j = tj % s;
            int td = t % T, gt = bd.g[td], ntd = (td + 1) % T;
            int nt = (t + 1) % Ptime;
            uint64_t tmp = dc;
            for (int r = 0; r < K; r++) { d_arr[r] = tmp % NL; tmp /= NL; }

            if (d_arr[0] != bd.V[td][mod_pos(j - 1, s)]) is_acc[i] = 1;

            // Upward carries from right (exact from band V!)
            int bv = bd.be[td][j];
            for (int r = 0; r < K; r++) {
                int v = d_arr[r] + bv;
                hi_a[r] = v % b;
                bv = v / b;
            }

            // Free downward carry a0 entering deepest cell d[K-1]
            for (int a0 = 0; a0 <= 1; a0++) {
                int av = a0;
                for (int r = K - 1; r >= 0; r--) {
                    int v = d_arr[r] + av;
                    lo_a[r] = v % b;
                    av = v / b;
                }
                int a_out = av; // entering col c_t (index j)
                int Vtj = bd.V[td][j];
                if (Vtj == b - 1 && a_out != bd.al[td][j]) continue; // breaks cols >= c_t + 1!

                int lo_top = (Vtj + a_out) % b;
                int hi_top = (gt == 0) ? bd.hi[td][j] : hi_a[0];
                int y_top = lo_top + hi_top;

                bool can_dh0 = (mode == "stat") || (mode == "cool") || (mode == "vel" && dh[t] == 0);
                bool can_dh1 = (mode == "cool" && cool == 0 && (!g1_only || gt == 1)) || (mode == "vel" && dh[t] == 1);

                // dh = 0
                if (can_dh0 && y_top == bd.V[ntd][j]) {
                    int ncool = (mode == "cool" && cool > 0) ? (cool - 1) : 0;
                    int nph = (nt * s + j) * G1 + ncool;
                    if (gt == 0) {
                        uint64_t ndc = 0;
                        for (int r = 0; r < K; r++) ndc += (uint64_t)(lo_a[r] + hi_a[r]) * pw[r];
                        int to = find_real(((uint64_t)nph << 44) | ndc);
                        if (to != -1) elist.push_back({i, to, 0});
                    } else {
                        // ny[0..K-2] deterministic; ny[K-1] = lo_a[K-1] + hL (hL in 0..b-1)
                        uint64_t base_ndc = 0;
                        for (int r = 0; r < K - 1; r++) base_ndc += (uint64_t)(lo_a[r] + hi_a[r + 1]) * pw[r];
                        for (int hL = 0; hL < b; hL++) {
                            uint64_t ndc = base_ndc + (uint64_t)(lo_a[K - 1] + hL) * pw[K - 1];
                            int to = find_real(((uint64_t)nph << 44) | ndc);
                            if (to != -1) elist.push_back({i, to, 0});
                        }
                    }
                }

                // dh = 1
                if (can_dh1) {
                    int ncool = (mode == "cool") ? G : 0;
                    int nj = (j + 1) % s;
                    int nph = (nt * s + nj) * G1 + ncool;
                    uint64_t ndc = (uint64_t)y_top;
                    for (int r = 1; r < K; r++) {
                        int val = lo_a[r - 1] + (gt == 0 ? hi_a[r - 1] : hi_a[r]);
                        ndc += (uint64_t)val * pw[r];
                    }
                    int to = find_real(((uint64_t)nph << 44) | ndc);
                    if (to != -1) elist.push_back({i, to, 1});
                }
            }
        }

        // Build CSR
        vector<int> head(N + 1, 0);
        for (const auto& e : elist) head[e.u + 1]++;
        for (int u = 0; u < N; u++) head[u + 1] += head[u];
        vector<int> to_a(elist.size());
        vector<uint8_t> pos_a(elist.size());
        vector<int> curp = head;
        for (const auto& e : elist) { int p = curp[e.u]++; to_a[p] = e.v; pos_a[p] = e.pos; }
        elist.clear(); elist.shrink_to_fit();

        // Tarjan SCC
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
                    int u = to_a[pi++];
                    if (idx[u] == -1) { work.back().second = pi; work.push_back({u, head[u]}); rec = true; break; }
                    else if (onst[u]) if (idx[u] < low[v]) low[v] = idx[u];
                }
                if (rec) continue;
                work.pop_back();
                if (!work.empty()) if (low[v] < low[work.back().first]) low[work.back().first] = low[v];
                if (low[v] == idx[v]) {
                    while (true) { int u = st.back(); st.pop_back(); onst[u] = 0; cid[u] = nc; if (u == v) break; }
                    nc++;
                }
            }
        }

        vector<int> csize(nc, 0);
        vector<uint8_t> has_acc(nc, 0), has_pos(nc, 0), has_self(nc, 0);
        for (int u = 0; u < N; u++) {
            int c = cid[u]; csize[c]++;
            if (is_acc[u]) has_acc[c] = 1;
            for (int p = head[u]; p < head[u + 1]; p++) {
                if (to_a[p] == u) has_self[c] = 1;
                if (pos_a[p] && cid[to_a[p]] == c) has_pos[c] = 1;
            }
        }
        vector<uint64_t> kept;
        long long nacc = 0;
        for (int i = 0; i < N; i++) {
            int c = cid[i];
            bool nt = (csize[c] > 1) || has_self[c];
            bool ok = nt && has_acc[c] && (!need_pos || has_pos[c]);
            if (ok) { kept.push_back(states[i]); if (is_acc[i]) nacc++; }
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (!quiet) {
            printf("  K=%d: cand=%d -> Cyc=%zu (acc=%lld) (%.2fs)\n", K, N, kept.size(), nacc, dt);
            fflush(stdout);
        }
        if (kept.empty()) { dead_K = K; return dead_K; }
        states.clear(); states.reserve(kept.size() * NL);
        for (uint64_t sk : kept) for (int z = 0; z < NL; z++) states.push_back(sk + (uint64_t)z * pw[K]);
        sort(states.begin(), states.end());
    }
    return 0; // alive through Kmax
}

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage:\n  %s stat B V_csv clk KMAX [cap] [quiet=0]\n"
                        "  %s cool B V_csv clk G KMAX [cap] [g1_only=0] [quiet=0]\n"
                        "  %s vel  B V_csv clk DH_STR KMAX [cap] [quiet=0]\n", argv[0], argv[0], argv[0]);
        return 1;
    }
    string mode = argv[1];
    int b = atoi(argv[2]);
    auto V0 = parse_csv(argv[3]);
    string clk = argv[4];
    Band bd = build_band(b, V0, clk);
    if (mode == "stat") {
        int Kmax = atoi(argv[5]);
        int cap = (argc >= 7) ? atoi(argv[6]) : 500000;
        bool quiet = (argc >= 8) ? (atoi(argv[7]) != 0) : false;
        if (!quiet) printf("BAND_LEFT STAT: b=%d s=%d T=%d clk=%s V=%s\n", b, bd.s, bd.T, clk.c_str(), argv[3]);
        int r = run_automaton(bd, "stat", 0, "", Kmax, cap, false, quiet);
        if (quiet) printf("%s\tT=%d\ts=%d\t%s\n", argv[3], bd.T, bd.s, r > 0 ? ("DEAD_K" + to_string(r)).c_str() : (r == 0 ? "ALIVE" : "CAP"));
    } else if (mode == "cool") {
        int G = atoi(argv[5]), Kmax = atoi(argv[6]);
        int cap = (argc >= 8) ? atoi(argv[7]) : 500000;
        bool g1 = (argc >= 9) ? (atoi(argv[8]) != 0) : false;
        bool quiet = (argc >= 10) ? (atoi(argv[9]) != 0) : false;
        if (!quiet) printf("BAND_LEFT COOL(G=%d,g1=%d): b=%d s=%d T=%d clk=%s V=%s\n", G, g1?1:0, b, bd.s, bd.T, clk.c_str(), argv[3]);
        int r = run_automaton(bd, "cool", G, "", Kmax, cap, g1, quiet);
        if (quiet) printf("%s\tT=%d\ts=%d\t%s\n", argv[3], bd.T, bd.s, r > 0 ? ("DEAD_K" + to_string(r)).c_str() : (r == 0 ? "ALIVE" : "CAP"));
    } else if (mode == "vel") {
        string dh = argv[5]; int Kmax = atoi(argv[6]);
        int cap = (argc >= 8) ? atoi(argv[7]) : 500000;
        bool quiet = (argc >= 9) ? (atoi(argv[8]) != 0) : false;
        if (!quiet) printf("BAND_LEFT VEL(%s): b=%d s=%d T=%d clk=%s V=%s\n", dh.c_str(), b, bd.s, bd.T, clk.c_str(), argv[3]);
        int r = run_automaton(bd, "vel", 0, dh, Kmax, cap, false, quiet);
        if (quiet) printf("%s\tT=%d\ts=%d\t%s\n", argv[3], bd.T, bd.s, r > 0 ? ("DEAD_K" + to_string(r)).c_str() : (r == 0 ? "ALIVE" : "CAP"));
    }
    return 0;
}

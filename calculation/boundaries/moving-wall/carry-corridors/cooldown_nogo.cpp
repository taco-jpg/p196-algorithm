// Exact Cooldown Automaton C_K(U, G) — All-Velocity Moving-Wall No-Go Prover!
// Theorem: For ANY RAA orbit on absorbing lattice U with ANY period N >= 1 and ANY shift D >= 1
// satisfying 0 < D/N <= 1/(G+1) (and h_t - x_t >= K eventually):
//   Pick any N-periodic schedule dh_t in {0,1} with sum(dh)=D and >= G zeros between consecutive 1s.
//   Shifting by m* = min_t (x_t - c_t) produces a closed walk in C_K(U, G) containing BOTH:
//     (a) at least one accepting vertex (w_0 != L[t][j]), AND
//     (b) at least one internal dh=1 edge!
//   Thus if Cyc_{acc,pos}(K0) == empty at some K0, NO moving wall with 0 < D/N <= 1/(G+1)
//   exists on U for ANY period N, ANY shift D, ANY wall width W, ANY inner band V!
#include <bits/stdc++.h>
using namespace std;

static inline int mod_pos(int a, int m) { return ((a % m) + m) % m; }

struct Lat {
    int b, d, m, Ts, Js;
    vector<int> g;
    vector<vector<int>> L, al, be;
};

static Lat load_lat(const string& path) {
    ifstream f(path);
    assert(f.good());
    Lat lat;
    int Lhead;
    f >> lat.b >> lat.d >> Lhead >> lat.m;
    lat.g.resize(lat.d);
    for (int t = 0; t < lat.d; t++) f >> lat.g[t];
    int tmp;
    for (int t = 0; t < lat.d; t++)
        for (int c = 0; c < Lhead; c++) f >> tmp;
    lat.L.assign(lat.d, vector<int>(lat.m));
    for (int t = 0; t < lat.d; t++)
        for (int j = 0; j < lat.m; j++) f >> lat.L[t][j];
    lat.al.assign(lat.d, vector<int>(lat.m, 0));
    lat.be.assign(lat.d, vector<int>(lat.m, 0));
    for (int t = 0; t < lat.d; t++) {
        const auto& x = lat.L[t];
        int st = -1;
        for (int i = 0; i < lat.m; i++) if (x[i] != lat.b - 1) { st = i; break; }
        assert(st != -1);
        int a = (x[st] >= lat.b) ? 1 : 0;
        for (int k = 1; k < lat.m; k++) {
            int i = (st + k) % lat.m;
            lat.al[t][i] = a; a = (x[i] + a >= lat.b) ? 1 : 0;
        }
        lat.al[t][st] = a;
        int h = (x[st] >= lat.b) ? 1 : 0;
        lat.be[t][st] = h;
        for (int k = 1; k < lat.m; k++) {
            int i = mod_pos(st - k, lat.m);
            h = (x[i] + h >= lat.b) ? 1 : 0; lat.be[t][i] = h;
        }
    }
    lat.Ts = lat.d; lat.Js = 0;
    for (int Ts = 1; Ts < lat.d; Ts++) {
        if (lat.d % Ts != 0) continue;
        bool gok = true;
        for (int t = 0; t < lat.d; t++) if (lat.g[(t + Ts) % lat.d] != lat.g[t]) { gok = false; break; }
        if (!gok) continue;
        for (int Js = 0; Js < lat.m; Js++) {
            bool lok = true;
            for (int t = 0; t < lat.d && lok; t++)
                for (int j = 0; j < lat.m; j++)
                    if (lat.L[(t + Ts) % lat.d][(j + Js) % lat.m] != lat.L[t][j]) { lok = false; break; }
            if (lok) { lat.Ts = Ts; lat.Js = Js; break; }
        }
        if (lat.Ts < lat.d) break;
    }
    return lat;
}

static inline void decode_w(uint64_t code, int K, int NL, int* w) {
    for (int i = 0; i < K; i++) { w[i] = code % NL; code /= NL; }
}
static inline uint64_t encode_w(const int* w, int K, int NL) {
    uint64_t code = 0, p = 1;
    for (int i = 0; i < K; i++) { code += (uint64_t)w[i] * p; p *= NL; }
    return code;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s LAT_FILE G KMAX [max_states=8000000] [use_sym=1] [g1_only=0]\n", argv[0]);
        return 1;
    }
    Lat lat = load_lat(argv[1]);
    int G = atoi(argv[2]); // min zeros between consecutive dh=1 steps (covers all 0 < v <= 1/(G+1)!)
    int Kmax = atoi(argv[3]);
    int max_states = (argc >= 5) ? atoi(argv[4]) : 8000000;
    bool use_sym = (argc >= 6) ? (atoi(argv[5]) != 0) : true;
    bool g1_only = (argc >= 7) ? (atoi(argv[6]) != 0) : false; // if 1: only take dh=1 on g_t==1 steps (still sound for v <= fold_rate/something!)

    int b = lat.b, d = lat.d, m = lat.m, NL = 2 * b - 1;
    int Ts = use_sym ? lat.Ts : lat.d;
    int Js = use_sym ? lat.Js : 0;
    int sym_mult = d / Ts;
    int G1 = G + 1; // cool in 0..G
    // Phase ph = (t * m + j) * G1 + cool. Check bits: ph < Ts*m*G1 <= 2000 < 2^11; wcode < 19^10 < 2^43.
    printf("COOLDOWN C_K(G=%d, v<=1/%d, g1_only=%d): %s (b=%d d=%d m=%d Ts=%d Js=%d sym=%dx)\n",
           G, G + 1, g1_only ? 1 : 0, argv[1], b, d, m, Ts, Js, sym_mult);

    vector<uint64_t> states;
    for (int t = 0; t < Ts; t++)
        for (int j = 0; j < m; j++)
            for (int cool = 0; cool <= G; cool++)
                for (int w0 = 0; w0 < NL; w0++) {
                    int ph = (t * m + j) * G1 + cool;
                    states.push_back(((uint64_t)ph << 44) | (uint64_t)w0);
                }
    sort(states.begin(), states.end());

    for (int K = 1; K <= Kmax; K++) {
        if ((int)states.size() > max_states) {
            printf("  K=%d: cand=%zu > cap=%d, stopping\n", K, states.size(), max_states);
            break;
        }
        auto t0 = chrono::steady_clock::now();
        int N = states.size();
        vector<uint64_t> pw(K + 1, 1);
        for (int i = 1; i <= K; i++) pw[i] = pw[i - 1] * NL;

        // For dh=1 edges: we match prefix of length K-1 at (nt, nj, cool=G).
        // Build prefix hubs ONLY for cool == G (the ONLY cool value entered by dh=1)!
        vector<uint64_t> pref_keys;
        int hub_off = N;
        if (K > 1) {
            pref_keys.reserve(N / G1 + 16);
            uint64_t modKm1 = pw[K - 1];
            for (uint64_t sk : states) {
                int ph = (int)(sk >> 44);
                if (ph % G1 != G) continue;
                uint64_t wc = sk & ((1ULL << 44) - 1);
                pref_keys.push_back(((uint64_t)ph << 44) | (wc % modKm1));
            }
            sort(pref_keys.begin(), pref_keys.end());
            pref_keys.erase(unique(pref_keys.begin(), pref_keys.end()), pref_keys.end());
        } else {
            // For K=1, dh=1 jumps to a single hub per (nt, nj, cool=G)
            for (int t = 0; t < Ts; t++)
                for (int j = 0; j < m; j++) {
                    int ph = (t * m + j) * G1 + G;
                    pref_keys.push_back((uint64_t)ph << 44);
                }
            sort(pref_keys.begin(), pref_keys.end());
        }
        int Ntot = N + (int)pref_keys.size();

        auto find_real = [&](uint64_t key) -> int {
            auto it = lower_bound(states.begin(), states.end(), key);
            return (it != states.end() && *it == key) ? (int)(it - states.begin()) : -1;
        };
        auto find_pref = [&](uint64_t key) -> int {
            auto it = lower_bound(pref_keys.begin(), pref_keys.end(), key);
            return (it != pref_keys.end() && *it == key) ? hub_off + (int)(it - pref_keys.begin()) : -1;
        };

        struct RawE { int u, v; uint8_t pos; };
        vector<RawE> elist;
        elist.reserve((size_t)N * 3);

        // Hub -> real state edges (for states with cool == G)
        uint64_t modKm1 = pw[K - 1];
        for (int i = 0; i < N; i++) {
            int ph = (int)(states[i] >> 44);
            if (ph % G1 != G) continue;
            uint64_t wc = states[i] & ((1ULL << 44) - 1);
            uint64_t pk = (K == 1) ? ((uint64_t)ph << 44) : (((uint64_t)ph << 44) | (wc % modKm1));
            int hid = find_pref(pk);
            if (hid != -1) elist.push_back({hid, i, 0});
        }

        vector<uint8_t> is_acc(N, 0);
        int w[20], lo[20], hi[20], y[20];
        for (int i = 0; i < N; i++) {
            uint64_t sk = states[i];
            int ph = (int)(sk >> 44);
            uint64_t wc = sk & ((1ULL << 44) - 1);
            int cool = ph % G1;
            int tj = ph / G1;
            int t = tj / m, j = tj % m;
            int gt = lat.g[t];
            bool wrap = (t + 1 == Ts);
            int nt = wrap ? 0 : (t + 1);
            int jsh = wrap ? Js : 0;
            int ntd = (t + 1) % d;
            decode_w(wc, K, NL, w);
            if (w[0] != lat.L[t][j]) is_acc[i] = 1;

            int a = lat.al[t][j];
            for (int c = 0; c < K; c++) { int v = w[c] + a; lo[c] = v % b; a = v / b; }
            int bexp = lat.be[t][j];
            int Lm1 = lat.L[t][mod_pos(j - 1, m)];

            for (int bK = 0; bK <= 1; bK++) {
                int be = bK;
                for (int c = K - 1; c >= 0; c--) { int v = w[c] + be; hi[c] = v % b; be = v / b; }
                if (be != bexp && !(gt == 1 && Lm1 != b - 1)) continue;
                int him1 = (Lm1 + be) % b;
                for (int c = 0; c < K; c++) y[c] = lo[c] + (gt == 0 ? hi[c] : (c == 0 ? him1 : hi[c - 1]));

                // 1. dh = 0 edge: cool -> max(0, cool - 1)
                {
                    int ncool = (cool > 0) ? (cool - 1) : 0;
                    int nj = mod_pos(j - jsh, m);
                    int nph = (nt * m + nj) * G1 + ncool;
                    int to = find_real(((uint64_t)nph << 44) | encode_w(y, K, NL));
                    if (to != -1) elist.push_back({i, to, 0});
                }

                // 2. dh = 1 edge: ONLY when cool == 0 (and gt==1 if g1_only), requires y[0] == L[ntd][j]!
                if (cool == 0 && (!g1_only || gt == 1) && y[0] == lat.L[ntd][j]) {
                    int nj = mod_pos(j + 1 - jsh, m);
                    int nph = (nt * m + nj) * G1 + G;
                    uint64_t pk = (K == 1) ? ((uint64_t)nph << 44) : (((uint64_t)nph << 44) | encode_w(y + 1, K - 1, NL));
                    int hid = find_pref(pk);
                    if (hid != -1) elist.push_back({i, hid, 1});
                }
            }
        }
        pref_keys.clear(); pref_keys.shrink_to_fit();

        // Build CSR
        vector<int> head(Ntot + 1, 0);
        for (const auto& e : elist) head[e.u + 1]++;
        for (int u = 0; u < Ntot; u++) head[u + 1] += head[u];
        vector<int> to_a(elist.size());
        vector<uint8_t> pos_a(elist.size());
        vector<int> curp = head;
        for (const auto& e : elist) { int p = curp[e.u]++; to_a[p] = e.v; pos_a[p] = e.pos; }
        elist.clear(); elist.shrink_to_fit();

        // Tarjan SCC
        vector<int> idx(Ntot, -1), low(Ntot, 0), comp_id(Ntot, -1), st;
        vector<uint8_t> onst(Ntot, 0);
        st.reserve(Ntot);
        int timer = 0, nc = 0;
        vector<pair<int, int>> work; work.reserve(Ntot);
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
                    else if (onst[u]) if (idx[u] < low[v]) low[v] = idx[u];
                }
                if (rec) continue;
                work.pop_back();
                if (!work.empty()) if (low[v] < low[work.back().first]) low[work.back().first] = low[v];
                if (low[v] == idx[v]) {
                    while (true) { int u = st.back(); st.pop_back(); onst[u] = 0; comp_id[u] = nc; if (u == v) break; }
                    nc++;
                }
            }
        }

        // Keep ONLY SCCs containing BOTH an accepting vertex AND an internal dh=1 edge!
        vector<uint8_t> has_acc(nc, 0), has_pos(nc, 0);
        for (int u = 0; u < N; u++) {
            int cu = comp_id[u];
            if (is_acc[u]) has_acc[cu] = 1;
            for (int p = head[u]; p < head[u + 1]; p++) {
                if (pos_a[p] && comp_id[to_a[p]] == cu) has_pos[cu] = 1;
            }
        }
        int n_good_scc = 0;
        for (int c = 0; c < nc; c++) if (has_acc[c] && has_pos[c]) n_good_scc++;

        vector<uint64_t> kept;
        long long n_acc_kept = 0;
        for (int i = 0; i < N; i++) {
            int ci = comp_id[i];
            if (has_acc[ci] && has_pos[ci]) {
                kept.push_back(states[i]);
                if (is_acc[i]) n_acc_kept++;
            }
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("  K=%d: cand=%d (Ntot=%d E=%zu) -> Cyc_acc_pos=%zu (acc=%lld, SCCs=%d) (%.2fs)\n",
               K, N, Ntot, to_a.size(), kept.size(), n_acc_kept, n_good_scc, dt);
        fflush(stdout);
        if (kept.empty()) break;

        uint64_t powK = pw[K];
        states.clear(); states.reserve(kept.size() * NL);
        for (uint64_t sk : kept) for (int z = 0; z < NL; z++) states.push_back(sk + (uint64_t)z * powK);
        sort(states.begin(), states.end());
    }
    return 0;
}

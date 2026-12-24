// Exact Sheared-Frame Lattice Relaxation R_K(U, dh) for arbitrary absorbing lattice U
// and arbitrary periodic frame-shift schedule dh_t in {0, 1} of period P (d | P).
// Soundness: for ANY moving-wall orbit of mean speed Q/P = sum(dh)/P on U (ANY period M*P,
// ANY wall width, ANY inner band V, even non-periodic interior!), taking c_min = min_t (x_t - c_t)
// gives an infinite closed walk in Cyc_acc(K) of R_K(U, dh)!
// Thus Cyc_acc(K0) == empty PROVES no moving wall of speed Q/P exists on U for ALL periods & widths!
#include <bits/stdc++.h>
using namespace std;

static inline int mod_pos(int a, int m) { return ((a % m) + m) % m; }

struct Lat {
    int b, d, m;
    vector<int> g;
    vector<vector<int>> L, al, be;
};

static Lat load_lat_from_file(const string& path) {
    ifstream f(path);
    assert(f.good());
    Lat lat;
    int Lhead;
    f >> lat.b >> lat.d >> Lhead >> lat.m;
    lat.g.resize(lat.d);
    for (int t = 0; t < lat.d; t++) f >> lat.g[t];
    // Skip Lhead head columns for d rows
    int tmp;
    for (int t = 0; t < lat.d; t++)
        for (int c = 0; c < Lhead; c++) f >> tmp;
    lat.L.assign(lat.d, vector<int>(lat.m));
    for (int t = 0; t < lat.d; t++)
        for (int j = 0; j < lat.m; j++) f >> lat.L[t][j];
    // Compute exact periodic carries al, be for every row t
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
            lat.al[t][i] = a;
            a = (x[i] + a >= lat.b) ? 1 : 0;
        }
        lat.al[t][st] = a;
        int h = (x[st] >= lat.b) ? 1 : 0;
        lat.be[t][st] = h;
        for (int k = 1; k < lat.m; k++) {
            int i = mod_pos(st - k, lat.m);
            h = (x[i] + h >= lat.b) ? 1 : 0;
            lat.be[t][i] = h;
        }
        // Verify row step matches L[(t+1)%d]
        int gt = lat.g[t];
        for (int c = 0; c < lat.m; c++) {
            int lo = (x[c] + lat.al[t][c]) % lat.b;
            int hi = (x[mod_pos(c - gt, lat.m)] + lat.be[t][mod_pos(c - gt + 1, lat.m)]) % lat.b;
            assert(lo + hi == lat.L[(t + 1) % lat.d][c]);
        }
    }
    return lat;
}

// Compute Cyc_acc(K) for a given phase orbit (or all phases) of R_K(U, dh)
struct State {
    int ph; // phase id = t * m + j
    uint64_t wcode; // base-(2b-1) encoding of w[0..K-1], w[0] most significant or least significant: w[0] + NL*(w[1] + ...)
};

static inline void decode_w(uint64_t code, int K, int NL, int* w) {
    for (int i = 0; i < K; i++) { w[i] = code % NL; code /= NL; }
}
static inline uint64_t encode_w(const int* w, int K, int NL) {
    uint64_t code = 0, p = 1;
    for (int i = 0; i < K; i++) { code += (uint64_t)w[i] * p; p *= NL; }
    return code;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s LAT_FILE DH_STR KMAX [max_states=2000000] [orbit_filter=-1]\n", argv[0]);
        return 1;
    }
    Lat lat = load_lat_from_file(argv[1]);
    string dhstr = argv[2];
    int Kmax = atoi(argv[3]);
    int max_states = (argc >= 5) ? atoi(argv[4]) : 2000000;
    int orbit_filter = (argc >= 6) ? atoi(argv[5]) : -1;

    int P = dhstr.size();
    assert(P % lat.d == 0);
    vector<int> dh(P);
    int Q = 0;
    for (int t = 0; t < P; t++) { dh[t] = dhstr[t] - '0'; Q += dh[t]; }
    int b = lat.b, d = lat.d, m = lat.m, NL = 2 * b - 1;

    // Partition phase graph (t in 0..P-1, j in 0..m-1) -> ((t+1)%P, (j+dh[t])%m) into orbits
    int Nph = P * m;
    vector<int> ph_orb(Nph, -1);
    int norb = 0;
    for (int t0 = 0; t0 < P; t0++) {
        for (int j0 = 0; j0 < m; j0++) {
            int s = t0 * m + j0;
            if (ph_orb[s] != -1) continue;
            int t = t0, j = j0;
            while (ph_orb[t * m + j] == -1) {
                ph_orb[t * m + j] = norb;
                j = (j + dh[t]) % m;
                t = (t + 1) % P;
            }
            norb++;
        }
    }
    printf("LAT=%s b=%d d=%d m=%d P=%d Q=%d speed=%.6f phase_orbits=%d\n",
           argv[1], b, d, m, P, Q, (double)Q / P, norb);

    int o_lo = (orbit_filter >= 0) ? orbit_filter : 0;
    int o_hi = (orbit_filter >= 0) ? orbit_filter + 1 : norb;

    for (int orb = o_lo; orb < o_hi; orb++) {
        vector<int> orb_phs;
        for (int ph = 0; ph < Nph; ph++) if (ph_orb[ph] == orb) orb_phs.push_back(ph);
        printf("--- Orbit %d (%zu phases) ---\n", orb, orb_phs.size());

        // K = 1 initial candidates: all (ph, w0)
        vector<pair<int, uint64_t>> states;
        for (int ph : orb_phs)
            for (int w0 = 0; w0 < NL; w0++) states.push_back({ph, (uint64_t)w0});

        for (int K = 1; K <= Kmax; K++) {
            if ((int)states.size() > max_states) {
                printf("  K=%d: cand=%zu > cap=%d, stopping orbit\n", K, states.size(), max_states);
                break;
            }
            auto t0 = chrono::steady_clock::now();
            int N = states.size();
            // Index states by (ph, wcode)
            // Also bucket by (ph, prefix of length K-1) for dh=1 transitions!
            // Wait: with w[0] least significant, shifting left by 1 gives y[1..K-1], which is prefix of length K-1!
            // Put w[0] MOST significant? No, if w[0] is least significant, then prefix of length K-1 is code % NL^(K-1).
            uint64_t powKm1 = 1;
            for (int i = 0; i < K - 1; i++) powKm1 *= NL;

            unordered_map<uint64_t, int> id_map;
            id_map.reserve(N * 2);
            // Key = ((uint64_t)ph << 44) | wcode  (safe up to K<=10 in base 10: 19^10 < 2^43!)
            unordered_map<uint64_t, vector<int>> pref_map;
            pref_map.reserve(N);

            vector<char> is_acc(N, 0);
            for (int i = 0; i < N; i++) {
                int ph = states[i].first;
                uint64_t wc = states[i].second;
                id_map[((uint64_t)ph << 44) | wc] = i;
                uint64_t pcode = wc % powKm1; // w[0..K-2]
                pref_map[((uint64_t)ph << 44) | pcode].push_back(i);
                int t = ph / m, j = ph % m;
                if ((int)(wc % NL) != lat.L[t % d][j]) is_acc[i] = 1;
            }

            // Build adjacency list
            vector<vector<int>> adj(N);
            int w[20], lo[20], hi[20], y[20];
            for (int i = 0; i < N; i++) {
                int ph = states[i].first;
                int t = ph / m, j = ph % m;
                int td = t % d, gt = lat.g[td], dht = dh[t];
                int nt = (t + 1) % P, nj = (j + dht) % m;
                int nph = nt * m + nj;
                int ntd = nt % d;
                decode_w(states[i].second, K, NL, w);

                int a = lat.al[td][j];
                for (int c = 0; c < K; c++) {
                    int v = w[c] + a;
                    lo[c] = v % b;
                    a = v / b;
                }
                int b_exp = lat.be[td][j];
                int jm1 = mod_pos(j - 1, m);
                int Lm1 = lat.L[td][jm1];

                for (int bK = 0; bK <= 1; bK++) {
                    int be = bK;
                    for (int c = K - 1; c >= 0; c--) {
                        int v = w[c] + be;
                        hi[c] = v % b;
                        be = v / b;
                    }
                    int b_out = be;
                    if (b_out != b_exp) {
                        if (!(gt == 1 && Lm1 != b - 1)) continue;
                    }
                    int hi_m1 = (Lm1 + b_out) % b;
                    for (int c = 0; c < K; c++) {
                        if (gt == 0) y[c] = lo[c] + hi[c];
                        else y[c] = lo[c] + (c == 0 ? hi_m1 : hi[c - 1]);
                    }
                    if (dht == 0) {
                        uint64_t nwc = encode_w(y, K, NL);
                        auto it = id_map.find(((uint64_t)nph << 44) | nwc);
                        if (it != id_map.end()) adj[i].push_back(it->second);
                    } else {
                        if (y[0] != lat.L[ntd][j]) continue;
                        uint64_t pcode = encode_w(y + 1, K - 1, NL);
                        auto it = pref_map.find(((uint64_t)nph << 44) | pcode);
                        if (it != pref_map.end()) {
                            for (int to : it->second) adj[i].push_back(to);
                        }
                    }
                }
                if (adj[i].size() > 1) {
                    sort(adj[i].begin(), adj[i].end());
                    adj[i].erase(unique(adj[i].begin(), adj[i].end()), adj[i].end());
                }
            }

            // Tarjan SCC: keep ONLY SCCs that are nontrivial AND contain at least one accepting state!
            vector<int> idx(N, -1), low(N, 0);
            vector<char> onst(N, 0);
            vector<int> st, keep;
            int cur = 0, n_acc_scc = 0, n_acc_st = 0;
            for (int r = 0; r < N; r++) {
                if (idx[r] != -1) continue;
                vector<pair<int, int>> work;
                work.push_back({r, 0});
                while (!work.empty()) {
                    int v = work.back().first, pi = work.back().second;
                    if (pi == 0) { idx[v] = low[v] = cur++; st.push_back(v); onst[v] = 1; }
                    bool rec = false;
                    while (pi < (int)adj[v].size()) {
                        int u = adj[v][pi++];
                        if (idx[u] == -1) { work.back().second = pi; work.push_back({u, 0}); rec = true; break; }
                        else if (onst[u]) low[v] = min(low[v], idx[u]);
                    }
                    if (rec) continue;
                    work.pop_back();
                    if (!work.empty()) low[work.back().first] = min(low[work.back().first], low[v]);
                    if (low[v] == idx[v]) {
                        vector<int> comp;
                        bool has_acc = false;
                        while (true) {
                            int u = st.back(); st.pop_back(); onst[u] = 0;
                            comp.push_back(u);
                            if (is_acc[u]) has_acc = true;
                            if (u == v) break;
                        }
                        bool nt = comp.size() > 1;
                        if (!nt) {
                            int u = comp[0];
                            for (int to : adj[u]) if (to == u) nt = true;
                        }
                        if (nt && has_acc) {
                            n_acc_scc++;
                            for (int u : comp) { keep.push_back(u); if (is_acc[u]) n_acc_st++; }
                        }
                    }
                }
            }
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("  K=%d: cand=%d -> Cyc_acc=%zu (acc=%d, SCCs=%d) (%.2fs)\n",
                   K, N, keep.size(), n_acc_st, n_acc_scc, dt);
            fflush(stdout);
            if (keep.empty()) break;

            // Lift: append a new top cell w[K] in 0..NL-1
            sort(keep.begin(), keep.end());
            uint64_t powK = powKm1 * NL;
            vector<pair<int, uint64_t>> nxt;
            nxt.reserve(keep.size() * NL);
            for (int id : keep) {
                int ph = states[id].first;
                uint64_t wc = states[id].second;
                for (int z = 0; z < NL; z++) nxt.push_back({ph, wc + (uint64_t)z * powK});
            }
            states = move(nxt);
        }
    }
    return 0;
}

// Joint (Wall, Unknown-Band-V) SAT Solver: searches BEYOND the s<=8 band census!
// Simultaneously finds a moving/stationary wall (or direct rooted exterior B) AND an arbitrary
// absorbing periodic band V of period sV (e.g. sV = 9..20) phase-locked at (N, D)!
// Modes:
//   wall   b U_csv clk N D W sV [timeout=15] [solver=minisat]
//   rooted b clk N W sV [timeout=15] [solver=minisat]
#include <bits/stdc++.h>
using namespace std;

static inline int mod_pos(int a, int m) { return ((a % m) + m) % m; }

struct BG {
    int b, n, T;
    vector<vector<int>> rows, al, be, lo, hi;
};

static BG compute_bg(int b, const vector<int>& U, const vector<int>& clock) {
    BG bg; bg.b = b; bg.n = U.size(); bg.T = clock.size();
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
            for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) add({-vs[i], -vs[j]});
            return;
        }
        int p = (int)ceil(sqrt((double)k)), q = (k + p - 1) / p;
        vector<int> R(p), C(q);
        for (int i = 0; i < p; i++) R[i] = new_var();
        for (int j = 0; j < q; j++) C[j] = new_var();
        for (int i = 0; i < p; i++) for (int j = i + 1; j < p; j++) add({-R[i], -R[j]});
        for (int i = 0; i < q; i++) for (int j = i + 1; j < q; j++) add({-C[i], -C[j]});
        for (int idx = 0; idx < k; idx++) { add({-vs[idx], R[idx / q]}); add({-vs[idx], C[idx % q]}); }
    }
    vector<int> alloc_oh(int sz, uint32_t mask) {
        vector<int> oh(sz, CF);
        int cnt = __builtin_popcount(mask);
        if (cnt == 0) { unsat_const = true; return oh; }
        if (cnt == 1) { oh[__builtin_ctz(mask)] = CT; return oh; }
        vector<int> vs; vs.reserve(cnt);
        for (uint32_t m = mask; m; m &= m - 1) { int v = __builtin_ctz(m); int z = new_var(); oh[v] = z; vs.push_back(z); }
        add(vs); add_amo(vs);
        return oh;
    }
};

static void emit_carry_cell(CNF& E, int b, const vector<int>& xoh, int alL, int alR, int beL, int beR) {
    int NL = 2 * b - 1;
    for (int v = 0; v < NL; v++) {
        int x = xoh[v];
        if (x == CF) continue;
        if (v == b - 1) {
            E.add({-x, -alL, alR}); E.add({-x, alL, -alR});
            E.add({-x, -beR, beL}); E.add({-x, beR, -beL});
        } else if (v < b - 1) {
            E.add({-x, -alR}); E.add({-x, -beL});
        } else {
            E.add({-x, alR}); E.add({-x, beL});
        }
    }
}

static void emit_g0_cell(CNF& E, int b, const vector<int>& xoh, const vector<int>& yoh, int alL, int beR) {
    int NL = 2 * b - 1;
    for (int v = 0; v < NL; v++) {
        if (xoh[v] == CF) continue;
        for (int a = 0; a <= 1; a++) {
            int d1 = (v + a) % b;
            for (int bb = 0; bb <= 1; bb++) {
                int w = d1 + (v + bb) % b;
                E.add({-xoh[v], a ? -alL : alL, bb ? -beR : beR, yoh[w]});
            }
        }
    }
    if (b % 2 == 0) {
        for (int w = 0; w < NL; w++) {
            if (yoh[w] == CF) continue;
            if (w % 2 == 0) { E.add({-yoh[w], -alL, beR}); E.add({-yoh[w], alL, -beR}); }
            else { E.add({-yoh[w], alL, beR}); E.add({-yoh[w], -alL, -beR}); }
        }
    }
}

static void emit_g1_lohi(CNF& E, int b, const vector<int>& xoh, int alL, int beR,
                         const vector<int>& lo, const vector<int>& hi) {
    int NL = 2 * b - 1;
    for (int v = 0; v < NL; v++) {
        if (xoh[v] == CF) continue;
        E.add({-xoh[v], alL, lo[v % b]});
        E.add({-xoh[v], -alL, lo[(v + 1) % b]});
        E.add({-xoh[v], beR, hi[v % b]});
        E.add({-xoh[v], -beR, hi[(v + 1) % b]});
    }
}

static void emit_g1_sum(CNF& E, int b, const vector<int>& lo, const vector<int>& hiPrev, const vector<int>& yoh) {
    for (int d1 = 0; d1 < b; d1++) {
        if (lo[d1] == CF) continue;
        for (int d2 = 0; d2 < b; d2++) {
            if (hiPrev[d2] == CF) continue;
            E.add({-lo[d1], -hiPrev[d2], yoh[d1 + d2]});
        }
    }
}

static int solve_cnf(const CNF& E, int timeout_s, const string& solver, vector<char>& model) {
    if (E.unsat_const) return 0;
    static atomic<int> seq{0};
    string fn = "/tmp/jbw_" + to_string(getpid()) + "_" + to_string(++seq) + ".cnf";
    FILE* f = fopen(fn.c_str(), "w");
    fprintf(f, "p cnf %d %zu\n", E.nv, E.cls.size());
    for (const auto& c : E.cls) { for (int l : c) fprintf(f, "%d ", l); fprintf(f, "0\n"); }
    fclose(f);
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
        if (l != CF && ((l > 0 && mod[l]) || (l < 0 && !mod[-l]))) return v;
    }
    return -1;
}

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    string mode = argv[1];
    bool is_rooted = (mode == "rooted");
    int b, N, D, W, sV, timeout_s;
    string clk_str, solver;
    vector<int> U;
    bool forbid_same_U = true;
    if (is_rooted) {
        // rooted b clk N W sV [to=15] [slv=minisat]
        b = atoi(argv[2]); clk_str = argv[3]; N = atoi(argv[4]); D = 0;
        W = atoi(argv[5]); sV = atoi(argv[6]);
        timeout_s = (argc >= 8) ? atoi(argv[7]) : 15;
        solver = (argc >= 9) ? argv[8] : "minisat";
    } else {
        // wall b U_csv clk N D W sV [to=15] [slv=minisat] [forbid_same=1]
        b = atoi(argv[2]); U = parse_csv(argv[3]); clk_str = argv[4];
        N = atoi(argv[5]); D = atoi(argv[6]); W = atoi(argv[7]); sV = atoi(argv[8]);
        timeout_s = (argc >= 10) ? atoi(argv[9]) : 15;
        solver = (argc >= 11) ? argv[10] : "minisat";
        forbid_same_U = (argc >= 12) ? (atoi(argv[11]) != 0) : true;
    }

    auto clock = make_clock(clk_str, N);
    int NL = 2 * b - 1;
    uint32_t FULL = (1u << NL) - 1u;
    uint32_t FULL_D = (1u << b) - 1u;

    BG bgU;
    int u = 0;
    if (!is_rooted) {
        u = U.size();
        bgU = compute_bg(b, U, clock);
        for (int k = 0; k < u; k++)
            if (bgU.rows[N][(k + D) % u] != U[k]) { printf("ERROR U phase lock failed\n"); return 2; }
    }

    auto t0 = chrono::steady_clock::now();
    CNF E;

    // 1. Allocate periodic ring V[t][0..sV-1]
    vector<vector<vector<int>>> V(N + 1, vector<vector<int>>(sV));
    for (int t = 0; t < N; t++)
        for (int k = 0; k < sV; k++) V[t][k] = E.alloc_oh(NL, FULL);
    for (int k = 0; k < sV; k++) V[N][k] = V[0][mod_pos(k - D, sV)];

    // Absorbing guard: at every t, at least one cell of V[t] != b - 1!
    for (int t = 0; t < N; t++) {
        vector<int> cl;
        for (int k = 0; k < sV; k++) cl.push_back(-V[t][k][b - 1]);
        E.add(cl);
    }

    // Also forbid trivial V = U (or any shift of U) in wall mode!
    if (!is_rooted && forbid_same_U) {
        int Lmatch = lcm(u, sV);
        for (int sh = 0; sh < u; sh++) {
            vector<int> cl;
            for (int k = 0; k < Lmatch; k++) cl.push_back(-V[0][k % sV][U[(sh + k) % u]]);
            E.add(cl);
        }
        // Also forbid constant 0 or constant 2b-2 bands? No, keep them or check! Actually constant 0/18 are DEAD on left anyway.
    }

    // Periodic ring carries and transitions for V
    vector<vector<int>> alV(N, vector<int>(sV)), beV(N, vector<int>(sV));
    vector<vector<vector<int>>> hiV(N);
    for (int t = 0; t < N; t++) {
        for (int k = 0; k < sV; k++) { alV[t][k] = E.new_var(); beV[t][k] = E.new_var(); }
        for (int k = 0; k < sV; k++)
            emit_carry_cell(E, b, V[t][k], alV[t][k], alV[t][(k + 1) % sV], beV[t][k], beV[t][(k + 1) % sV]);
        if (clock[t] == 0) {
            for (int k = 0; k < sV; k++)
                emit_g0_cell(E, b, V[t][k], V[t + 1][k], alV[t][k], beV[t][(k + 1) % sV]);
        } else {
            vector<vector<int>> lo(sV), hi(sV);
            for (int k = 0; k < sV; k++) {
                lo[k] = E.alloc_oh(b, FULL_D);
                hi[k] = E.alloc_oh(b, FULL_D);
                emit_g1_lohi(E, b, V[t][k], alV[t][k], beV[t][(k + 1) % sV], lo[k], hi[k]);
            }
            for (int k = 0; k < sV; k++)
                emit_g1_sum(E, b, lo[k], hi[mod_pos(k - 1, sV)], V[t + 1][k]);
            hiV[t] = move(hi);
        }
    }

    // 2. Comoving wall / rooted exterior X[t][0..W-1]
    vector<int> L(N + 1);
    for (int t = 0; t <= N; t++) L[t] = (t * D) / N;
    vector<vector<vector<int>>> X(N + 1, vector<vector<int>>(W));
    for (int t = 0; t < N; t++) {
        for (int j = 0; j < W; j++) {
            uint32_t m = FULL;
            if (is_rooted && j == 0) m &= ~1u; // leading pair >= 1!
            X[t][j] = E.alloc_oh(NL, m);
        }
    }
    for (int j = 0; j < W; j++) X[N][j] = X[0][j];

    // Constant one-hot helper
    auto const_oh = [&](int val) {
        vector<int> oh(NL, CF); oh[val] = CT; return oh;
    };

    for (int t = 0; t < N; t++) {
        int gt = clock[t], dL = L[t + 1] - L[t];
        int Rpos = L[t] + W;
        int idxV = mod_pos(Rpos, sV);
        int idxVn = (idxV + 1) % sV;

        // Strip has W+1 columns: j=0..W-1 are X[t][j], j=W is V[t][idxV]
        vector<int> al(W + 2), be(W + 2);
        for (int j = 1; j <= W; j++) { al[j] = E.new_var(); be[j] = E.new_var(); }

        // Left boundary j=0
        int hi_left_val = -1; // if fixed constant digit
        int be0_var = CF;
        if (is_rooted) {
            al[0] = CF;
            be[0] = gt ? CT : CF;
            if (gt == 1) hi_left_val = 1;
        } else {
            al[0] = bgU.al[t][mod_pos(L[t], u)] ? CT : CF;
            int Lm1 = bgU.rows[t][mod_pos(L[t] - 1, u)];
            int bexp = bgU.be[t][mod_pos(L[t], u)];
            if (gt == 0 || Lm1 == b - 1) {
                be[0] = bexp ? CT : CF;
                if (gt == 1) hi_left_val = (Lm1 + bexp) % b;
            } else {
                be[0] = E.new_var();
                be0_var = be[0];
            }
        }
        // Right boundary j=W+1 coupled directly to V!
        al[W + 1] = alV[t][idxVn];
        be[W + 1] = beV[t][idxVn];

        // Carries for j=0..W
        for (int j = 0; j < W; j++) emit_carry_cell(E, b, X[t][j], al[j], al[j + 1], be[j], be[j + 1]);
        emit_carry_cell(E, b, V[t][idxV], al[W], al[W + 1], be[W], be[W + 1]);

        auto target_y = [&](int j) -> vector<int> {
            int nj = j - dL;
            if (nj < 0) return const_oh(bgU.rows[t + 1][mod_pos(L[t], u)]);
            if (nj < W) return X[t + 1][nj];
            return V[t + 1][idxV]; // nj == W (dL == 0, j == W)
        };

        if (gt == 0) {
            for (int j = 0; j < W; j++) emit_g0_cell(E, b, X[t][j], target_y(j), al[j], be[j + 1]);
            emit_g0_cell(E, b, V[t][idxV], target_y(W), al[W], be[W + 1]);
        } else {
            vector<vector<int>> lo(W + 1), hi(W + 1);
            for (int j = 0; j < W; j++) {
                lo[j] = E.alloc_oh(b, FULL_D);
                hi[j] = E.alloc_oh(b, FULL_D);
                emit_g1_lohi(E, b, X[t][j], al[j], be[j + 1], lo[j], hi[j]);
            }
            lo[W] = E.alloc_oh(b, FULL_D);
            hi[W] = E.alloc_oh(b, FULL_D);
            emit_g1_lohi(E, b, V[t][idxV], al[W], be[W + 1], lo[W], hi[W]);

            // j = 0 uses hi_left
            vector<int> y0 = target_y(0);
            if (hi_left_val >= 0) {
                for (int d1 = 0; d1 < b; d1++) E.add({-lo[0][d1], y0[d1 + hi_left_val]});
            } else {
                int Lm1 = bgU.rows[t][mod_pos(L[t] - 1, u)];
                int h0 = Lm1 % b, h1 = (Lm1 + 1) % b;
                for (int d1 = 0; d1 < b; d1++) {
                    E.add({-lo[0][d1], be0_var, y0[d1 + h0]});
                    E.add({-lo[0][d1], -be0_var, y0[d1 + h1]});
                }
            }
            for (int j = 1; j <= W; j++) emit_g1_sum(E, b, lo[j], hi[j - 1], target_y(j));
        }
    }

    vector<char> mod;
    int ans = solve_cnf(E, timeout_s, solver, mod);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("JOINT_%s %s vars=%d cls=%zu time=%.2fs",
           is_rooted ? "ROOTED" : "WALL",
           ans == 1 ? "SAT" : (ans == 0 ? "UNSAT" : "TIMEOUT"), E.nv, E.cls.size(), dt);
    if (ans == 1) {
        printf(" W=[");
        for (int j = 0; j < W; j++) printf("%d%s", decode_oh(X[0][j], mod), j + 1 < W ? "," : "");
        printf("] V=[");
        for (int k = 0; k < sV; k++) printf("%d%s", decode_oh(V[0][k], mod), k + 1 < sV ? "," : "");
        printf("]");
    }
    printf("\n");
    return 0;
}

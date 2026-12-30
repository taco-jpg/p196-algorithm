// Fast streaming-CNF Two-Band Moving-Seam SAT Solver!
// Supports:
//   - Arbitrary base B, bands W0 (m0) and W1 (m1), clock g[0..N-1]
//   - Arbitrary left shift Q_L (W0 grows by Q_L) and right shift Q_R (W1 erodes by Q_R, so |J'| = |J| + Q_R - Q_L!)
//   - comoving=1 (J' == J, requires Q_L == Q_R) or comoving=0 (multi-state edge J0 -> J1 with J1 FREE!)
//   - Also supports neutral wires (W = [B-1]) via explicit CD string!
//
// Compile: g++ -O3 -std=c++17 moving_seam_fast.cpp -o /tmp/moving_seam_fast
#include <bits/stdc++.h>
using namespace std;

struct Band {
    int B, m, T, r9;
    vector<int> g;
    vector<vector<int>> rows, cs, ds, dhs;
};

static Band build_band(int B, const vector<int>& W, const vector<int>& g) {
    Band bd; bd.B = B; bd.m = W.size(); bd.T = g.size(); bd.g = g;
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
        bd.cs.push_back(move(cr)); bd.ds.push_back(move(dr)); bd.dhs.push_back(move(dhr));
        bd.rows.push_back(move(nxt));
    }
    return bd;
}

static vector<int> parse_csv(const string& s) {
    vector<int> out; stringstream ss(s); string tok;
    while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
    return out;
}

static inline int modp(int a, int m) { int r = a % m; return r < 0 ? r + m : r; }

// Usage: ./moving_seam_fast BASE W0_CSV W1_CSV CLOCK_STR QL QR JLEN R0 R1 COMOVING TIMEOUT [CNF_PATH]
int main(int argc, char** argv) {
    if (argc < 12) {
        fprintf(stderr, "Usage: %s BASE W0 W1 CLK QL QR JLEN R0 R1 COMOVING TIMEOUT [CNF]\n", argv[0]);
        return 1;
    }
    int B = atoi(argv[1]);
    vector<int> W0_raw = parse_csv(argv[2]);
    vector<int> W1_raw = parse_csv(argv[3]);
    string clk = argv[4];
    int QL = atoi(argv[5]), QR = atoi(argv[6]), Jlen = atoi(argv[7]);
    int r0 = atoi(argv[8]), r1 = atoi(argv[9]);
    int comoving = atoi(argv[10]);
    int timeout = atoi(argv[11]);
    string cnf_path = (argc > 12) ? argv[12] : "/tmp/ms_fast.cnf";

    int N = clk.size(), m0 = W0_raw.size(), m1 = W1_raw.size();
    vector<int> g(N);
    for (int t = 0; t < N; t++) g[t] = clk[t] - '0';
    vector<int> W0(m0), W1(m1);
    for (int i = 0; i < m0; i++) W0[i] = W0_raw[(i + r0) % m0];
    for (int i = 0; i < m1; i++) W1[i] = W1_raw[(i + r1) % m1];
    Band bd0 = build_band(B, W0, g);
    Band bd1 = build_band(B, W1, g);

    int Jlen_out = Jlen + QR - QL;
    assert(Jlen_out >= 0);
    if (comoving) assert(QL == QR);

    // Exact per-step causal cone radii (100% sound by Cone Lemma!):
    vector<int> r_cone_t(N + 1, 0), l_cone_t(N + 1, 0);
    for (int t = 0; t < N; t++) {
        int run9 = 0;
        while (run9 < m0 && bd0.rows[t][modp(-1 - r_cone_t[t] - run9, m0)] == B - 1) run9++;
        r_cone_t[t + 1] = max(0, r_cone_t[t] + 1 - g[t] + run9);
        int run9r = 0;
        while (run9r < m1 && bd1.rows[t][modp(l_cone_t[t] + run9r, m1)] == B - 1) run9r++;
        l_cone_t[t + 1] = l_cone_t[t] + 1 + run9r;
    }
    int r_max = *max_element(r_cone_t.begin(), r_cone_t.end());
    int l_max = *max_element(l_cone_t.begin(), l_cone_t.end());
    int padL = max(6, r_max + bd0.r9 + 3) + max(0, -QL);
    int padR = max(6, l_max + bd1.r9 + 3) + max(0, QL + Jlen_out - Jlen);
    int W_cols = padL + max(Jlen, QL + Jlen_out) + padR;

    int Mv = 2 * B - 1;
    int nv = 0;
    auto alloc = [&](int k) { int base = nv + 1; nv += k; return base; };
    vector<vector<int>> S(N + 1, vector<int>(W_cols));
    vector<vector<int>> DL(N, vector<int>(W_cols)), DH(N, vector<int>(W_cols));
    vector<vector<int>> C(N, vector<int>(W_cols + 1)), D(N, vector<int>(W_cols + 1));
    for (int t = 0; t <= N; t++) for (int j = 0; j < W_cols; j++) S[t][j] = alloc(Mv);
    for (int t = 0; t < N; t++) {
        for (int j = 0; j < W_cols; j++) { DL[t][j] = alloc(B); DH[t][j] = alloc(B); }
        for (int j = 0; j <= W_cols; j++) { C[t][j] = alloc(1); D[t][j] = alloc(1); }
    }

    string body_path = cnf_path + ".body";
    FILE* fp = fopen(body_path.c_str(), "w");
    assert(fp);
    long long ncl = 0;
    auto c1 = [&](int a) { fprintf(fp, "%d 0\n", a); ncl++; };
    auto c2 = [&](int a, int b) { fprintf(fp, "%d %d 0\n", a, b); ncl++; };
    auto c3 = [&](int a, int b, int c) { fprintf(fp, "%d %d %d 0\n", a, b, c); ncl++; };
    auto onehot = [&](int base, int k) {
        for (int i = 0; i < k; i++) fprintf(fp, "%d ", base + i);
        fprintf(fp, "0\n"); ncl++;
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++) c2(-(base + i), -(base + j));
    };

    // Pin cells outside the causal cone at EVERY step t (100% sound unit propagation!)
    // Also only emit onehot + full transition clauses for active columns inside [lo_t - 1, hi_t + 1]!
    vector<int> lo_col(N + 1), hi_col(N + 1);
    for (int t = 0; t <= N; t++) {
        lo_col[t] = max(0, padL - r_cone_t[t]);
        hi_col[t] = min(W_cols, padL + Jlen + l_cone_t[t]);
    }
    for (int t = 0; t <= N; t++) {
        for (int j = 0; j < W_cols; j++) {
            onehot(S[t][j], Mv);
            if (j < lo_col[t]) c1(S[t][j] + bd0.rows[t][modp(j - padL, m0)]);
            else if (j >= hi_col[t]) c1(S[t][j] + bd1.rows[t][modp(j - padL - Jlen, m1)]);
        }
    }

    for (int t = 0; t < N; t++) {
        int act_lo = max(0, min(lo_col[t], lo_col[t + 1]) - bd0.r9 - 2);
        int act_hi = min(W_cols, max(hi_col[t], hi_col[t + 1]) + bd1.r9 + 2);
        c1(bd0.cs[t][modp(act_lo - padL, m0)] ? C[t][act_lo] : -C[t][act_lo]);
        int din1 = bd1.ds[t][modp(act_hi - 1 - padL - Jlen, m1)];
        c1(din1 ? D[t][act_hi] : -D[t][act_hi]);
        int dhm1 = bd0.dhs[t][modp(act_lo - 1 - padL, m0)];
        for (int j = act_lo; j < act_hi; j++) {
            onehot(DL[t][j], B);
            onehot(DH[t][j], B);
            int cin = C[t][j], cout = C[t][j + 1];
            int din = D[t][j + 1], dout = D[t][j];
            for (int s = 0; s < Mv; s++) {
                int sv = S[t][j] + s;
                for (int c = 0; c <= 1; c++) {
                    int cl = c ? -cin : cin;
                    c3(-sv, cl, DL[t][j] + ((s + c) % B));
                    c3(-sv, cl, (s + c >= B) ? cout : -cout);
                }
                for (int d = 0; d <= 1; d++) {
                    int dl = d ? -din : din;
                    c3(-sv, dl, DH[t][j] + ((s + d) % B));
                    c3(-sv, dl, (s + d >= B) ? dout : -dout);
                }
            }
            if (g[t] == 0) {
                for (int a = 0; a < B; a++)
                    for (int b = 0; b < B; b++)
                        c3(-(DL[t][j] + a), -(DH[t][j] + b), S[t + 1][j] + a + b);
            } else if (j > act_lo) {
                for (int a = 0; a < B; a++)
                    for (int b = 0; b < B; b++)
                        c3(-(DL[t][j] + a), -(DH[t][j - 1] + b), S[t + 1][j] + a + b);
            } else {
                for (int a = 0; a < B; a++) c2(-(DL[t][act_lo] + a), S[t + 1][act_lo] + a + dhm1);
            }
        }
    }

    // t = N: W0_N on [0, padL + QL), W1_N on [padL + QL + Jlen_out, W_cols)
    for (int j = 0; j < padL + QL; j++) c1(S[N][j] + bd0.rows[N][modp(j - padL, m0)]);
    for (int j = padL + QL + Jlen_out; j < W_cols; j++) c1(S[N][j] + bd1.rows[N][modp(j - padL - Jlen, m1)]);

    if (comoving) {
        for (int i = 0; i < Jlen; i++)
            for (int v = 0; v < Mv; v++) {
                c2(-(S[0][padL + i] + v), S[N][padL + QL + i] + v);
                c2(-(S[N][padL + QL + i] + v), S[0][padL + i] + v);
            }
    }
    fclose(fp);

    FILE* fout = fopen(cnf_path.c_str(), "w");
    fprintf(fout, "p cnf %d %lld\n", nv, ncl);
    FILE* fin = fopen(body_path.c_str(), "r");
    char buf[65536]; size_t r;
    while ((r = fread(buf, 1, sizeof(buf), fin)) > 0) fwrite(buf, 1, r, fout);
    fclose(fin); fclose(fout); remove(body_path.c_str());

    string out_path = cnf_path + ".out";
    char cmd[512];
    snprintf(cmd, sizeof(cmd), "timeout %d cadical -q %s > %s", timeout, cnf_path.c_str(), out_path.c_str());
    int rc = system(cmd);
    int code = WIFEXITED(rc) ? WEXITSTATUS(rc) : -1;
    remove(cnf_path.c_str());
    if (code == 10) {
        vector<uint8_t> val(nv + 1, 0);
        ifstream ifs(out_path);
        string line;
        while (getline(ifs, line)) {
            if (line.size() > 2 && line[0] == 'v' && line[1] == ' ') {
                stringstream ss(line.substr(2));
                int x; while (ss >> x) if (x > 0 && x <= nv) val[x] = 1;
            }
        }
        remove(out_path.c_str());
        auto pick = [&](int base) { for (int i = 0; i < Mv; i++) if (val[base + i]) return i; return -1; };
        printf("SAT QL=%d QR=%d Jlen=%d r0=%d r1=%d J0=", QL, QR, Jlen, r0, r1);
        for (int i = 0; i < Jlen; i++) printf("%s%d", i ? "," : "", pick(S[0][padL + i]));
        printf(" JN=");
        for (int i = 0; i < Jlen_out; i++) printf("%s%d", i ? "," : "", pick(S[N][padL + QL + i]));
        printf("\n");
    } else if (code == 20) {
        remove(out_path.c_str());
        printf("UNSAT QL=%d QR=%d Jlen=%d r0=%d r1=%d\n", QL, QR, Jlen, r0, r1);
    } else {
        remove(out_path.c_str());
        printf("TIMEOUT(%d) QL=%d QR=%d Jlen=%d r0=%d r1=%d\n", code, QL, QR, Jlen, r0, r1);
    }
    return 0;
}

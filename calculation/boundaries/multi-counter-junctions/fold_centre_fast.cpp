// Fast streaming-CNF Fold-Centre SAT generator (uses <5 MB RAM even for B=25, P=90!)
// Calls `cadical -q` directly on generated CNF file and prints SAT model C_full!
// Compile: g++ -O3 -std=c++17 fold_centre_fast.cpp -o /tmp/fold_centre_fast
#include <bits/stdc++.h>
using namespace std;

struct Band {
    int B, m, T;
    vector<int> g;
    vector<vector<int>> rows, cs, ds, dhs;
};

static Band build_band(int B, const vector<int>& W, const vector<int>& g) {
    Band bd; bd.B = B; bd.m = W.size(); bd.T = g.size(); bd.g = g;
    bd.rows.push_back(W);
    for (int t = 0; t < bd.T; t++) {
        const auto& w = bd.rows.back();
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
    assert(bd.rows[bd.T] == bd.rows[0]);
    return bd;
}

static vector<int> parse_csv(const string& s) {
    vector<int> out; stringstream ss(s); string tok;
    while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
    return out;
}

int main(int argc, char** argv) {
    if (argc < 8) {
        fprintf(stderr, "Usage: %s BASE W_CSV CLOCK_STR CLEN ROT KPAD TIMEOUT [CNF_PATH]\n", argv[0]);
        return 1;
    }
    int B = atoi(argv[1]);
    vector<int> W0 = parse_csv(argv[2]);
    string clk = argv[3];
    int Clen = atoi(argv[4]);
    int rot = atoi(argv[5]);
    int kpad = atoi(argv[6]);
    int timeout = atoi(argv[7]);
    string cnf_path = (argc > 8) ? argv[8] : "/tmp/fc_fast.cnf";

    int N = clk.size(), m = W0.size();
    vector<int> g(N); int S_ov = 0;
    for (int t = 0; t < N; t++) { g[t] = clk[t] - '0'; S_ov += g[t]; }
    assert(S_ov % 2 == 0);
    int Q = S_ov / 2;
    assert(Q % m == 0);

    vector<int> W(m);
    for (int i = 0; i < m; i++) W[i] = W0[(i + rot) % m];
    Band bd = build_band(B, W, g);

    int pad = kpad * m, kc = Clen / 2;
    vector<int> p(N + 1), h(N + 1);
    p[0] = Clen % 2; h[0] = pad + kc;
    for (int t = 0; t < N; t++) {
        p[t + 1] = p[t] ^ g[t];
        h[t + 1] = h[t] + ((p[t] == 1 && g[t] == 1) ? 1 : 0);
    }
    assert(p[N] == p[0] && h[N] == h[0] + Q);

    int Mv = 2 * B - 1;
    // Allocate variable IDs
    int nv = 0;
    auto alloc = [&](int k) { int base = nv + 1; nv += k; return base; };
    vector<vector<int>> S(N + 1), DL(N), DH(N), C(N), D(N);
    vector<int> Mid(N + 1, 0), DM(N, 0);
    for (int t = 0; t <= N; t++) {
        S[t].resize(h[t]);
        for (int j = 0; j < h[t]; j++) S[t][j] = alloc(Mv);
        if (p[t]) Mid[t] = alloc(Mv);
    }
    for (int t = 0; t < N; t++) {
        DL[t].resize(h[t]); DH[t].resize(h[t]); C[t].resize(h[t] + 1); D[t].resize(h[t] + 1);
        for (int j = 0; j < h[t]; j++) { DL[t][j] = alloc(B); DH[t][j] = alloc(B); }
        for (int j = 0; j <= h[t]; j++) { C[t][j] = alloc(1); D[t][j] = alloc(1); }
        if (p[t]) DM[t] = alloc(B);
    }

    // Stream clauses to temp body file first so we can prepend exact header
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

    for (int t = 0; t <= N; t++) {
        for (int j = 0; j < h[t]; j++) onehot(S[t][j], Mv);
        if (p[t]) onehot(Mid[t], Mv);
    }
    for (int t = 0; t < N; t++) {
        for (int j = 0; j < h[t]; j++) { onehot(DL[t][j], B); onehot(DH[t][j], B); }
        if (p[t]) onehot(DM[t], B);
    }

    for (int t = 0; t < N; t++) {
        c1(bd.cs[t][0] ? C[t][0] : -C[t][0]);
        for (int j = 0; j < h[t]; j++) {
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
            } else if (j > 0) {
                for (int a = 0; a < B; a++)
                    for (int b = 0; b < B; b++)
                        c3(-(DL[t][j] + a), -(DH[t][j - 1] + b), S[t + 1][j] + a + b);
            } else {
                int dhm1 = bd.dhs[t][m - 1];
                for (int a = 0; a < B; a++) c2(-(DL[t][0] + a), S[t + 1][0] + a + dhm1);
            }
        }
        if (p[t] == 0) {
            c2(-D[t][h[t]], C[t][h[t]]);
            c2(D[t][h[t]], -C[t][h[t]]);
            if (g[t] == 1) {
                for (int b = 0; b < B; b++) c2(-(DH[t][h[t] - 1] + b), Mid[t + 1] + 2 * b);
            }
        } else {
            int cin = C[t][h[t]], dout = D[t][h[t]];
            for (int s = 0; s < Mv; s++) {
                int sv = Mid[t] + s;
                for (int c = 0; c <= 1; c++) {
                    int cl = c ? -cin : cin;
                    c3(-sv, cl, DM[t] + ((s + c) % B));
                    c3(-sv, cl, (s + c >= B) ? dout : -dout);
                }
            }
            if (g[t] == 0) {
                for (int a = 0; a < B; a++) c2(-(DM[t] + a), Mid[t + 1] + 2 * a);
            } else {
                for (int a = 0; a < B; a++)
                    for (int b = 0; b < B; b++)
                        c3(-(DM[t] + a), -(DH[t][h[t] - 1] + b), S[t + 1][h[t]] + a + b);
            }
        }
    }

    for (int j = 0; j < pad; j++) c1(S[0][j] + bd.rows[0][j % m]);
    for (int j = 0; j < pad + Q; j++) c1(S[N][j] + bd.rows[0][j % m]);
    for (int i = 0; i < kc; i++)
        for (int v = 0; v < Mv; v++) {
            c2(-(S[0][pad + i] + v), S[N][pad + Q + i] + v);
            c2(-(S[N][pad + Q + i] + v), S[0][pad + i] + v);
        }
    if (p[0]) {
        for (int v = 0; v < Mv; v++) {
            c2(-(Mid[0] + v), Mid[N] + v);
            c2(-(Mid[N] + v), Mid[0] + v);
        }
    }
    fclose(fp);

    // Prepend header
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
        auto pick = [&](int base, int k) {
            for (int i = 0; i < k; i++) if (val[base + i]) return i;
            return -1;
        };
        printf("SAT B=%d Clen=%d rot=%d C=", B, Clen, rot);
        vector<int> ch;
        for (int i = 0; i < kc; i++) ch.push_back(pick(S[0][pad + i], Mv));
        for (size_t i = 0; i < ch.size(); i++) printf("%s%d", i ? "," : "", ch[i]);
        if (p[0]) printf("%s%d", ch.empty() ? "" : ",", pick(Mid[0], Mv));
        for (int i = (int)ch.size() - 1; i >= 0; i--) printf(",%d", ch[i]);
        printf("\n");
    } else if (code == 20) {
        remove(out_path.c_str());
        printf("UNSAT B=%d Clen=%d rot=%d\n", B, Clen, rot);
    } else {
        remove(out_path.c_str());
        printf("TIMEOUT(%d) B=%d Clen=%d rot=%d\n", code, B, Clen, rot);
    }
    return 0;
}

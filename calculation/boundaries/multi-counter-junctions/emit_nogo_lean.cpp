// Lean 4 Literal-Trie Witness Emitter for P196.MultiCounterJunction.NoGo / NoGoRAA!
// Emits zero-allocation literal `Trie NodeCert` + literal `Trie UnifiedState` + chunked
// `directLevelOK` theorems checked via `decide +kernel` (zero `peelCore`, zero `Trie.insert` in kernel).
//
// Compile: g++ -O3 -std=c++17 calculation/boundaries/multi-counter-junctions/emit_nogo_lean.cpp -o /tmp/emit_nogo_lean
// Usage:
//   emit_nogo_lean BASE W_CSV CLOCK MASK_A KMAX CAP WIRE_CD MODE(total|growth) CHUNK_SIZE OUT_LEAN
//                  [MOD_NAME DEF_NAME [K_START K_END PREV_IMPORT PREV_NS]]
//
// Notes:
//   - OUT_LEAN = "-" runs a dry run + full C++ self-verification of directLevelOK without writing a file.
//   - CHUNK_SIZE <= 0 defaults to 250 prev states per `decide +kernel` chunk.
//   - Optional K_START..K_END splits a large witness across multiple Lean modules cleanly.
#include <bits/stdc++.h>
using namespace std;

struct Band {
    int B, m, T, r9, sumG, LP;
    bool is_wire;
    vector<int> g;
    vector<vector<int>> rows, cs, ds, dls, dhs;
};

static inline int modp(int a, int m) { int r = a % m; return r < 0 ? r + m : r; }

static Band build_band(int B, const vector<int>& W, const vector<int>& g, const string& cd_str = "") {
    Band bd;
    bd.B = B; bd.m = W.size(); bd.T = g.size(); bd.g = g;
    bd.sumG = 0; for (int x : g) bd.sumG += x;
    bd.is_wire = !cd_str.empty();
    if (bd.is_wire) {
        assert(bd.m == 1 && W[0] == B - 1);
        bd.r9 = 0; bd.LP = 0;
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
    bd.LP = bd.r9 + 2;
    return bd;
}

struct UKey {
    uint64_t w;
    uint16_t meta;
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

// Matches NoGo.lean's `encodeState b m st` BIT-FOR-BIT!
static uint64_t encode_lean_key(int B, int m, int bits, int ph, const UKey& uk) {
    (void)m;
    uint64_t M = (uint64_t)(2 * B - 1);
    uint64_t cm = (1ULL << bits) - 1;
    int is_f = get_is_fold(uk.meta), len = get_len(uk.meta), par = get_par(uk.meta), mid = get_mid(uk.meta);
    uint64_t metaTag = 0;
    if (is_f) {
        if (!par) metaTag = 1ULL + (uint64_t)len * (uint64_t)(B + 1);
        else metaTag = 2ULL + (uint64_t)mid + (uint64_t)len * (uint64_t)(B + 1);
    }
    __uint128_t wCode = 0;
    for (int i = len - 1; i >= 0; i--) {
        uint64_t cell = (uk.w >> (i * bits)) & cm;
        wCode = wCode * M + cell;
    }
    __uint128_t key128 = (wCode * 2048 + metaTag) * 4096 + (uint64_t)ph;
    assert(key128 <= (unsigned __int128)UINT64_MAX);
    return (uint64_t)key128;
}

// Binary trie matching `Trie.lookupFuel 64` in NoGo.lean BIT-FOR-BIT!
template <typename T>
struct CTrie {
    struct Node {
        bool has_val = false;
        T val{};
        int l = -1, r = -1;
        int leaves = 0;
    };
    vector<Node> nodes;

    void clear() { nodes.clear(); }
    bool empty() const { return nodes.empty(); }

    void insert(uint64_t key, const T& val) {
        if (nodes.empty()) nodes.push_back(Node{});
        int cur = 0;
        uint64_t k = key;
        for (int depth = 0; depth < 64 && k != 0; depth++) {
            bool go_l = (k & 1ULL) != 0;
            int child = go_l ? nodes[cur].l : nodes[cur].r;
            if (child == -1) {
                child = (int)nodes.size();
                nodes.push_back(Node{});
                if (go_l) nodes[cur].l = child;
                else nodes[cur].r = child;
            }
            cur = child;
            k >>= 1;
        }
        assert(!nodes[cur].has_val); // guarantee zero key collisions!
        nodes[cur].has_val = true;
        nodes[cur].val = val;
    }

    const T* lookup(uint64_t key) const {
        if (nodes.empty()) return nullptr;
        int cur = 0;
        uint64_t k = key;
        for (int fuel = 64; ; fuel--) {
            if (cur == -1) return nullptr;
            if (fuel == 0 || k == 0) {
                return nodes[cur].has_val ? &nodes[cur].val : nullptr;
            }
            cur = (k & 1ULL) ? nodes[cur].l : nodes[cur].r;
            k >>= 1;
        }
    }

    int compute_leaves(int idx = 0) {
        if (idx == -1 || nodes.empty()) return 0;
        int c = nodes[idx].has_val ? 1 : 0;
        if (nodes[idx].l != -1) c += compute_leaves(nodes[idx].l);
        if (nodes[idx].r != -1) c += compute_leaves(nodes[idx].r);
        nodes[idx].leaves = c;
        return c;
    }
};

struct CertVal {
    int rk;
    int kind;
    long long pot;
};

struct StateVal {
    int ph;
    UKey uk;
};

static vector<int> tarjan_all(int n, const vector<uint32_t>& head, const vector<uint32_t>& edges,
                              int& num_sccs, vector<uint8_t>& is_cyclic) {
    vector<int> idx(n, -1), low(n, 0), comp(n, -1);
    vector<uint8_t> onst(n, 0);
    vector<int> st; st.reserve(n / 4 + 16);
    vector<pair<int, uint32_t>> work; work.reserve(1024);
    int timer = 0; num_sccs = 0;
    is_cyclic.clear();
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
                    int cnt = 0;
                    while (true) {
                        int w = st.back(); st.pop_back(); onst[w] = 0;
                        comp[w] = num_sccs; cnt++;
                        if (w == v) break;
                    }
                    bool cyc = (cnt > 1);
                    if (!cyc) {
                        for (uint32_t e = head[v]; e < head[v + 1]; e++) {
                            if ((int)(edges[e] >> 1) == v) { cyc = true; break; }
                        }
                    }
                    is_cyclic.push_back(cyc ? 1 : 0);
                    num_sccs++;
                }
            }
        }
    }
    return comp;
}

static bool compute_mumin_pot(const vector<int>& scc_nodes, const vector<int>& local_id,
                              const vector<uint32_t>& head, const vector<uint32_t>& edges,
                              int cid, const vector<int>& comp,
                              long long num, long long denom, long long mult,
                              vector<long long>& dist_out) {
    int n = scc_nodes.size();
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
                int x = cur, len = 0; long long sum_a = 0;
                do { sum_a += pred_a[x]; x = pred[x]; len++; } while (x != cur && len <= n);
                if (x == cur && denom * sum_a <= num * (long long)len) return true;
                return false;
            }
            vis[cur] = step; cur = pred[cur];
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
    dist_out = move(dist);
    return false;
}

static vector<int> parse_csv(const string& s) {
    vector<int> out; stringstream ss(s); string tok;
    while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
    return out;
}

static const char* kind_abbr(int k) {
    static const char* s[] = {"KT", "KF", "KP", "KS", "KK"};
    return s[k];
}

static void emit_cert_val(FILE* fp, const CertVal& cv) {
    if (cv.pot == 0) {
        fprintf(fp, "(C0 %d %s)", cv.rk, kind_abbr(cv.kind));
    } else if (cv.pot > 0) {
        fprintf(fp, "(C %d %s %lld)", cv.rk, kind_abbr(cv.kind), cv.pot);
    } else {
        fprintf(fp, "(C %d %s (%lld))", cv.rk, kind_abbr(cv.kind), cv.pot);
    }
}

static void emit_state_val(FILE* fp, const StateVal& sv, int m, int bits) {
    uint64_t cm = (1ULL << bits) - 1;
    int p = sv.ph / m, rho = sv.ph % m;
    int is_f = get_is_fold(sv.uk.meta), len = get_len(sv.uk.meta);
    int par = get_par(sv.uk.meta), mid = get_mid(sv.uk.meta);
    if (!is_f) {
        fprintf(fp, "(UB %d %d [", p, rho);
    } else {
        fprintf(fp, "(UF %d %d %s %d [", p, rho, par ? "true" : "false", mid);
    }
    for (int i = 0; i < len; i++) {
        if (i) fputc(',', fp);
        fprintf(fp, "%llu", (unsigned long long)((sv.uk.w >> (i * bits)) & cm));
    }
    fputs("])", fp);
}

// Inline serialization of a trie subtree (compact single-letter constructors)
template <typename T, typename EmitVal>
static void emit_trie_inline(FILE* fp, const CTrie<T>& tr, int idx, EmitVal&& emit_val) {
    if (idx == -1) { fputc('E', fp); return; }
    const auto& nd = tr.nodes[idx];
    if (!nd.has_val) {
        if (nd.l == -1 && nd.r == -1) { fputc('E', fp); }
        else if (nd.l != -1 && nd.r == -1) {
            fputs("(Z0 ", fp); emit_trie_inline(fp, tr, nd.l, emit_val); fputc(')', fp);
        } else if (nd.l == -1 && nd.r != -1) {
            fputs("(Z1 ", fp); emit_trie_inline(fp, tr, nd.r, emit_val); fputc(')', fp);
        } else {
            fputs("(Z ", fp); emit_trie_inline(fp, tr, nd.l, emit_val);
            fputc(' ', fp); emit_trie_inline(fp, tr, nd.r, emit_val); fputc(')', fp);
        }
    } else {
        if (nd.l == -1 && nd.r == -1) {
            fputs("(L ", fp); emit_val(fp, nd.val); fputc(')', fp);
        } else {
            fputs("(S ", fp); emit_val(fp, nd.val);
            fputc(' ', fp); emit_trie_inline(fp, tr, nd.l, emit_val);
            fputc(' ', fp); emit_trie_inline(fp, tr, nd.r, emit_val); fputc(')', fp);
        }
    }
}

// Representation of a split trie skeleton for chunked `directLevelOK` proofs!
struct SplitNode {
    string name;     // Lean def name (without namespace prefix)
    bool is_leaf;    // true => <= max_leaves, emitted inline and verified directly by `decide +kernel`
    bool has_val;    // only relevant if !is_leaf
    StateVal val;    // only relevant if !is_leaf && has_val
    int left_id;     // index into SplitPlan.nodes, or -1
    int right_id;    // index into SplitPlan.nodes, or -1
    int leaves;
};

struct SplitPlan {
    vector<SplitNode> nodes;
    int root_id = -1;
};

// Pure planning pass for StateVal trie (deterministically computes chunk names matching emit_trie_split)
static pair<string, int> plan_trie_split(const CTrie<StateVal>& tr, int idx,
                                         const string& base_name, int max_leaves,
                                         int& sub_cnt, bool is_root, SplitPlan& plan) {
    assert(idx != -1);
    const auto& nd = tr.nodes[idx];
    if (nd.leaves <= max_leaves) {
        string nm = is_root ? base_name : (base_name + "_s" + to_string(sub_cnt++));
        int id = (int)plan.nodes.size();
        SplitNode sn;
        sn.name = nm; sn.is_leaf = true; sn.has_val = false;
        sn.left_id = -1; sn.right_id = -1; sn.leaves = nd.leaves;
        plan.nodes.push_back(sn);
        return {nm, id};
    }
    int lid = -1, rid = -1;
    if (nd.l != -1) lid = plan_trie_split(tr, nd.l, base_name, max_leaves, sub_cnt, false, plan).second;
    if (nd.r != -1) rid = plan_trie_split(tr, nd.r, base_name, max_leaves, sub_cnt, false, plan).second;
    string nm = is_root ? base_name : (base_name + "_s" + to_string(sub_cnt++));
    int id = (int)plan.nodes.size();
    SplitNode sn;
    sn.name = nm; sn.is_leaf = false; sn.has_val = nd.has_val;
    if (nd.has_val) sn.val = nd.val;
    sn.left_id = lid; sn.right_id = rid; sn.leaves = nd.leaves;
    plan.nodes.push_back(sn);
    return {nm, id};
}

// Emit a CTrie<T> as def/private def subtrees whose inline bodies each have <= max_leaves leaves
template <typename T, typename EmitVal>
static string emit_trie_split(FILE* fp, const CTrie<T>& tr, int idx,
                              const string& base_name, const string& type_str,
                              const string& vis, int max_leaves, int& sub_cnt,
                              bool is_root, EmitVal&& emit_val) {
    assert(idx != -1);
    const auto& nd = tr.nodes[idx];
    if (nd.leaves <= max_leaves) {
        string nm = is_root ? base_name : (base_name + "_s" + to_string(sub_cnt++));
        fprintf(fp, "%sdef %s : %s :=\n  ", vis.c_str(), nm.c_str(), type_str.c_str());
        emit_trie_inline(fp, tr, idx, emit_val);
        fprintf(fp, "\n\n");
        return nm;
    }
    string lnm = "E", rnm = "E";
    if (nd.l != -1) lnm = emit_trie_split(fp, tr, nd.l, base_name, type_str, vis, max_leaves, sub_cnt, false, emit_val);
    if (nd.r != -1) rnm = emit_trie_split(fp, tr, nd.r, base_name, type_str, vis, max_leaves, sub_cnt, false, emit_val);
    string nm = is_root ? base_name : (base_name + "_s" + to_string(sub_cnt++));
    fprintf(fp, "%sdef %s : %s := ", vis.c_str(), nm.c_str(), type_str.c_str());
    if (!nd.has_val) {
        if (nd.l != -1 && nd.r == -1) fprintf(fp, "Z0 %s\n", lnm.c_str());
        else if (nd.l == -1 && nd.r != -1) fprintf(fp, "Z1 %s\n", rnm.c_str());
        else fprintf(fp, "Z %s %s\n", lnm.c_str(), rnm.c_str());
    } else {
        fputs("S ", fp); emit_val(fp, nd.val);
        fprintf(fp, " %s %s\n", lnm.c_str(), rnm.c_str());
    }
    if (is_root) fputc('\n', fp);
    return nm;
}

int main(int argc, char** argv) {
    if (argc < 11) {
        fprintf(stderr,
            "Usage: %s BASE W_CSV CLOCK MASK_A KMAX CAP WIRE_CD MODE(total|growth) CHUNK_SIZE OUT_LEAN "
            "[MOD_NAME DEF_NAME [K_START K_END PREV_IMPORT PREV_NS]]\n", argv[0]);
        return 1;
    }
    int B = atoi(argv[1]);
    vector<int> W = parse_csv(argv[2]);
    string clk = argv[3], maskA = argv[4];
    int Kmax = atoi(argv[5]);
    long long cap = atoll(argv[6]);
    string cd = (string(argv[7]) != "-") ? argv[7] : "";
    bool allowStat = (string(argv[8]) == "growth");
    int chunk_size = atoi(argv[9]);
    if (chunk_size <= 0) chunk_size = 250;
    string out_path = argv[10];
    string mod_name = (argc > 11) ? argv[11] : "WitnessMod";
    string def_name = (argc > 12) ? argv[12] : "w";
    int k_start = (argc > 13) ? atoi(argv[13]) : 1;
    int k_end   = (argc > 14) ? atoi(argv[14]) : 0; // 0 => all levels up to K_proved
    string prev_import = (argc > 15) ? argv[15] : "";
    string prev_ns     = (argc > 16) ? argv[16] : "";
    const int CERT_SPLIT_LEAVES = 350;

    vector<int> g(clk.size()), A(maskA.size());
    for (size_t i = 0; i < clk.size(); i++) g[i] = clk[i] - '0';
    for (size_t i = 0; i < maskA.size(); i++) A[i] = maskA[i] - '0';
    Band bd = build_band(B, W, g, cd);

    int M = 2 * B - 1, m = bd.m, T = bd.T, P = A.size();
    int bits = 0; while ((1 << bits) < M) bits++;
    uint64_t cell_mask = (1ULL << bits) - 1;
    int Lphase = P * m, LP = bd.LP;

    struct LevelData {
        int K;
        long long mult;
        int cand_cnt;
        int live0_cnt;
        int keep_cnt;
        int killed_mumin;
        CTrie<CertVal> certTrie;
        CTrie<StateVal> nextTrie;
        SplitPlan nextPlan;
    };
    vector<LevelData> levels;

    vector<vector<UKey>> rec(Lphase);
    for (int ph = 0; ph < Lphase; ph++) rec[ph].push_back(UKey{0ULL, mk_meta(0, 0, 0, 0)});

    bool proved = false;
    long long total_cand_all = 0, total_live0_all = 0;
    for (int K = 1; K <= Kmax; K++) {
        long long total_cand = 0;
        for (int ph = 0; ph < Lphase; ph++) {
            for (const UKey& uk : rec[ph]) {
                if (!get_is_fold(uk.meta)) total_cand += M + 1 + B;
                else total_cand += 1;
            }
        }
        assert(total_cand <= cap);
        int N = (int)total_cand;
        total_cand_all += N;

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
            for (const UKey& prev : rec[ph]) {
                if (!get_is_fold(prev.meta)) {
                    uint16_t mb = mk_meta(0, K, 0, 0);
                    for (int f = 0; f < M; f++) {
                        UKey uk{prev.w | ((uint64_t)f << shift), mb};
                        id_of[ph][uk] = (int32_t)node_k.size(); node_ph.push_back(ph); node_k.push_back(uk);
                    }
                    {
                        UKey uk{prev.w, mk_meta(1, K - 1, 0, 0)};
                        id_of[ph][uk] = (int32_t)node_k.size(); node_ph.push_back(ph); node_k.push_back(uk);
                    }
                    for (int mid = 0; mid < B; mid++) {
                        UKey uk{prev.w, mk_meta(1, K - 1, 1, mid)};
                        id_of[ph][uk] = (int32_t)node_k.size(); node_ph.push_back(ph); node_k.push_back(uk);
                    }
                } else {
                    id_of[ph][prev] = (int32_t)node_k.size(); node_ph.push_back(ph); node_k.push_back(prev);
                }
            }
        }
        rec.clear();
        N = (int)node_k.size();

        vector<uint32_t> head(N + 1, 0), edges;
        edges.reserve((size_t)N * 3);
        vector<uint8_t> has_any_edge(N, 0);
        vector<int> Sin(LP + K + 2), dl(LP + K + 2), dh(LP + K + 2), Sout(LP + K + 2);
        vector<uint32_t> local_e;

        for (int u = 0; u < N; u++) {
            head[u] = (uint32_t)edges.size();
            local_e.clear();
            int ph = node_ph[u], p = ph / m, rho = ph % m;
            int t = p % T, np = (p + 1) % P, nt = np % T;
            int allow_a = A[p];
            UKey uk = node_k[u];
            if (!get_is_fold(uk.meta)) {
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
                    // Matches NoGo.lean's `unifiedEdges`: e0 is ALWAYS non-empty once we pass `isWire` & `ok0`!
                    has_any_edge[u] = 1;
                    {
                        int nph = np * m + rho; uint64_t nw = 0;
                        for (int i = 0; i < K; i++) nw |= ((uint64_t)Sout[LP + i] << (i * bits));
                        auto it = id_of[nph].find(UKey{nw, mk_meta(0, K, 0, 0)});
                        if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 0u);
                    }
                    if (allow_a && Sout[LP] == bd.rows[nt][rho]) {
                        int nrho = modp(rho + 1, m), nph = np * m + nrho;
                        uint64_t base_nw = 0;
                        for (int i = 0; i < K - 1; i++) base_nw |= ((uint64_t)Sout[LP + 1 + i] << (i * bits));
                        uint16_t mb = mk_meta(0, K, 0, 0);
                        for (int f = 0; f < M; f++) {
                            auto it = id_of[nph].find(UKey{base_nw | ((uint64_t)f << shift), mb});
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                        }
                        if (bd.g[t] == 0) {
                            auto it = id_of[nph].find(UKey{base_nw, mk_meta(1, K - 1, 0, 0)});
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                            for (int mid = 0; mid < B; mid++) {
                                auto it2 = id_of[nph].find(UKey{base_nw, mk_meta(1, K - 1, 1, mid)});
                                if (it2 != id_of[nph].end()) local_e.push_back(((uint32_t)it2->second << 1) | 1u);
                            }
                        } else {
                            int nmid = dh[Ltot - 1];
                            auto it = id_of[nph].find(UKey{base_nw, mk_meta(1, K - 1, 1, nmid)});
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 1u);
                        }
                    }
                }
            } else {
                int L = get_len(uk.meta), par = get_par(uk.meta), mid = get_mid(uk.meta);
                int Ltot = LP + L;
                for (int i = 0; i < LP; i++) Sin[i] = bd.rows[t][modp(rho - LP + i, m)];
                for (int i = 0; i < L; i++) Sin[LP + i] = (int)((uk.w >> (i * bits)) & cell_mask);
                int c = bd.cs[t][modp(rho - LP, m)];
                for (int i = 0; i < Ltot; i++) { int z = Sin[i] + c; dl[i] = z % B; c = z / B; }
                int d_fold = c, dmid_out = 0;
                if (par == 1) { int zm = 2 * mid + c; dmid_out = zm % B; d_fold = zm / B; }
                int d = d_fold;
                for (int i = Ltot - 1; i >= 0; i--) { int z = Sin[i] + d; dh[i] = z % B; d = z / B; }
                if (!(bd.is_wire && d != bd.ds[t][0])) {
                    int dh_m1 = bd.dhs[t][modp(rho - LP - 1, m)];
                    int nL = L, npar = par, nmid = 0;
                    if (bd.g[t] == 0) {
                        for (int i = 0; i < Ltot; i++) Sout[i] = dl[i] + dh[i];
                        nL = L; npar = par; nmid = (par == 1) ? dmid_out : 0;
                    } else {
                        if (Ltot > 0) { Sout[0] = dl[0] + dh_m1; for (int i = 1; i < Ltot; i++) Sout[i] = dl[i] + dh[i - 1]; }
                        if (par == 0) { nL = L; npar = 1; nmid = (Ltot > 0) ? dh[Ltot - 1] : dh_m1; }
                        else { nL = L + 1; npar = 0; nmid = 0; Sout[Ltot] = dmid_out + ((Ltot > 0) ? dh[Ltot - 1] : dh_m1); }
                    }
                    bool ok0 = true;
                    for (int i = 0; i < LP; i++) if (Sout[i] != bd.rows[nt][modp(rho - LP + i, m)]) { ok0 = false; break; }
                    if (ok0) {
                        has_any_edge[u] = 1;
                        {
                            int nph = np * m + rho; uint64_t nw = 0;
                            for (int i = 0; i < nL; i++) nw |= ((uint64_t)Sout[LP + i] << (i * bits));
                            UKey dst = (nL == K) ? UKey{nw, mk_meta(0, K, 0, 0)} : UKey{nw, mk_meta(1, nL, npar, nmid)};
                            auto it = id_of[nph].find(dst);
                            if (it != id_of[nph].end()) local_e.push_back(((uint32_t)it->second << 1) | 0u);
                        }
                        if (allow_a && nL >= 1 && Sout[LP] == bd.rows[nt][rho]) {
                            int nrho = modp(rho + 1, m), nph = np * m + nrho, nL2 = nL - 1;
                            uint64_t nw = 0;
                            for (int i = 0; i < nL2; i++) nw |= ((uint64_t)Sout[LP + 1 + i] << (i * bits));
                            auto it = id_of[nph].find(UKey{nw, mk_meta(1, nL2, npar, nmid)});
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

        // Induced subgraph on `live0 = { u in cand : has_any_edge[u] == 1 }`!
        // Every node NOT in `live0` has `unifiedEdges == []`, so `directLevelOK` passes with `lookup = none`!
        vector<int> old_to_new(N, -1), new_to_old;
        new_to_old.reserve(N);
        for (int u = 0; u < N; u++) {
            if (has_any_edge[u]) {
                old_to_new[u] = (int)new_to_old.size();
                new_to_old.push_back(u);
            }
        }
        int Nc = (int)new_to_old.size();
        total_live0_all += Nc;

        vector<uint32_t> chead(Nc + 1, 0), cedges;
        cedges.reserve(edges.size());
        for (int nu = 0; nu < Nc; nu++) {
            chead[nu] = (uint32_t)cedges.size();
            int u = new_to_old[nu];
            for (uint32_t ei = head[u]; ei < head[u + 1]; ei++) {
                int v = (int)(edges[ei] >> 1), a = (int)(edges[ei] & 1);
                if (old_to_new[v] != -1) cedges.push_back(((uint32_t)old_to_new[v] << 1) | (uint32_t)a);
            }
        }
        chead[Nc] = (uint32_t)cedges.size();

        int num_sccs = 0;
        vector<uint8_t> is_cyclic;
        auto comp = tarjan_all(Nc, chead, cedges, num_sccs, is_cyclic);

        vector<vector<int>> scc_nodes(num_sccs);
        vector<int> local_id(Nc, -1);
        vector<long long> scc_f0(num_sccs, 0), scc_a1(num_sccs, 0), scc_bg(num_sccs, 0);
        for (int nu = 0; nu < Nc; nu++) {
            int cid = comp[nu];
            local_id[nu] = (int)scc_nodes[cid].size();
            scc_nodes[cid].push_back(nu);
            if (!is_cyclic[cid]) continue;
            int u = new_to_old[nu];
            int ph = node_ph[u]; UKey uk = node_k[u];
            int is_f = get_is_fold(uk.meta), len = get_len(uk.meta);
            bool is_front = is_f ? (len == 0 || ((uint8_t)(uk.w & cell_mask) != bg0[ph]))
                                 : ((uint8_t)(uk.w & cell_mask) != bg0[ph]);
            if (is_front) scc_f0[cid]++;
            if (!is_f && uk.w == bg_code[ph]) scc_bg[cid]++;
            for (uint32_t ei = chead[nu]; ei < chead[nu + 1]; ei++) {
                if ((cedges[ei] & 1u) && comp[cedges[ei] >> 1] == cid) scc_a1[cid]++;
            }
        }

        long long level_mult = 1;
        for (int c = 0; c < num_sccs; c++) {
            if (is_cyclic[c] && scc_f0[c] > 0 && !(allowStat && scc_a1[c] == 0) &&
                scc_bg[c] == 0 && scc_a1[c] > 0) {
                level_mult = max(level_mult, (long long)scc_nodes[c].size() + 1);
            }
        }

        vector<int> scc_kind(num_sccs, 0);
        vector<long long> node_pot(Nc, 0);
        int keep_sccs = 0, killed_mumin = 0;
        for (int c = 0; c < num_sccs; c++) {
            if (!is_cyclic[c]) { scc_kind[c] = 0; continue; }
            if (scc_f0[c] == 0) { scc_kind[c] = 1; continue; }
            if (allowStat && scc_a1[c] == 0) { scc_kind[c] = 3; continue; }
            if (scc_bg[c] == 0 && scc_a1[c] > 0) {
                vector<long long> dist;
                bool has_le = compute_mumin_pot(scc_nodes[c], local_id, chead, cedges, c, comp,
                                                bd.sumG, 2LL * T, level_mult, dist);
                if (!has_le) {
                    scc_kind[c] = 2; killed_mumin++;
                    for (size_t i = 0; i < scc_nodes[c].size(); i++) node_pot[scc_nodes[c][i]] = dist[i];
                    continue;
                }
            }
            scc_kind[c] = 4; keep_sccs++;
        }
        if (killed_mumin == 0) level_mult = 1;

        LevelData ld;
        ld.K = K; ld.mult = level_mult;
        ld.cand_cnt = N; ld.live0_cnt = Nc; ld.killed_mumin = killed_mumin;

        int keep_cnt = 0;
        rec.assign(Lphase, {});
        for (int nu = 0; nu < Nc; nu++) {
            int u = new_to_old[nu];
            int cu = comp[nu], ku = scc_kind[cu];
            uint64_t key = encode_lean_key(B, m, bits, node_ph[u], node_k[u]);
            ld.certTrie.insert(key, CertVal{cu, ku, node_pot[nu]});
            if (ku == 4) {
                keep_cnt++;
                rec[node_ph[u]].push_back(node_k[u]);
                ld.nextTrie.insert(key, StateVal{node_ph[u], node_k[u]});
            }
        }
        ld.keep_cnt = keep_cnt;
        ld.certTrie.compute_leaves();
        ld.nextTrie.compute_leaves();

        // Full C++ self-verification matching Lean's `directLevelOK` BIT-FOR-BIT!
        for (int u = 0; u < N; u++) {
            uint64_t ku_key = encode_lean_key(B, m, bits, node_ph[u], node_k[u]);
            const CertVal* du = ld.certTrie.lookup(ku_key);
            if (!du) {
                assert(!has_any_edge[u]);
                continue;
            }
            assert(has_any_edge[u]);
            if (du->kind == 4) {
                const StateVal* sv = ld.nextTrie.lookup(ku_key);
                assert(sv && sv->ph == node_ph[u] && sv->uk == node_k[u]);
            }
            int ph = node_ph[u]; UKey uk = node_k[u];
            int is_f = get_is_fold(uk.meta), len = get_len(uk.meta);
            bool is_front = is_f ? (len == 0 || ((uint8_t)(uk.w & cell_mask) != bg0[ph]))
                                 : ((uint8_t)(uk.w & cell_mask) != bg0[ph]);
            for (uint32_t ei = head[u]; ei < head[u + 1]; ei++) {
                int v = (int)(edges[ei] >> 1), a = (int)(edges[ei] & 1);
                uint64_t kv_key = encode_lean_key(B, m, bits, node_ph[v], node_k[v]);
                const CertVal* dv = ld.certTrie.lookup(kv_key);
                if (!dv) continue;
                assert(dv->rk <= du->rk);
                if (dv->rk == du->rk) {
                    assert(dv->kind == du->kind);
                    assert(du->kind != 0);
                    if (du->kind == 1) assert(!is_front);
                    else if (du->kind == 2) {
                        long long w = level_mult * (2LL * T * a - bd.sumG) - 1;
                        assert(dv->pot <= du->pot + w);
                    } else if (du->kind == 3) assert(allowStat && a == 0);
                }
            }
        }

        // Compute deterministic SplitPlan for nextTrie (without emitting yet)
        if (!ld.nextTrie.empty()) {
            int sc = 0;
            string nbase = def_name + "_next_" + to_string(K);
            auto p = plan_trie_split(ld.nextTrie, 0, nbase, chunk_size, sc, true, ld.nextPlan);
            ld.nextPlan.root_id = p.second;
        }

        int leaf_chunks = 0;
        for (const auto& sn : ld.nextPlan.nodes) if (sn.is_leaf) leaf_chunks++;
        printf("  K=%2d: cand=%6d live0=%6d keep=%5d keep_sccs=%d killed_mumin=%d mult=%lld next_chunks=%d\n",
               K, N, Nc, keep_cnt, keep_sccs, killed_mumin, level_mult, leaf_chunks);
        fflush(stdout);

        levels.push_back(move(ld));
        if (keep_cnt == 0) { proved = true; break; }
    }

    if (!proved) {
        fprintf(stderr, "ERROR: Did not reach keep_cnt == 0 within Kmax=%d!\n", Kmax);
        return 2;
    }

    int K_proved = (int)levels.size();
    if (k_end <= 0 || k_end > K_proved) k_end = K_proved;
    assert(1 <= k_start && k_start <= k_end && k_end <= K_proved);

    if (out_path == "-") {
        printf("DRY RUN + DIRECT-LEVEL SELF-CHECK OK: K_proved=%d total_cand=%lld total_live0=%lld\n",
               K_proved, total_cand_all, total_live0_all);
        return 0;
    }

    FILE* fp = fopen(out_path.c_str(), "w");
    assert(fp);

    if (k_start == 1) {
        fprintf(fp, "import P196.Bands.MultiCounterJunction.NoGoRAA\n\n");
    } else {
        assert(!prev_import.empty() && !prev_ns.empty());
        fprintf(fp, "import %s\n\n", prev_import.c_str());
    }
    fprintf(fp, "namespace %s\n\n", mod_name.c_str());
    fprintf(fp, "open MultiCounterJunction.NoGo\n\n");
    fprintf(fp, "private abbrev KT : SccKind := SccKind.transient\n");
    fprintf(fp, "private abbrev KF : SccKind := SccKind.noFront\n");
    fprintf(fp, "private abbrev KP : SccKind := SccKind.tooFast\n");
    fprintf(fp, "private abbrev KS : SccKind := SccKind.stationary\n");
    fprintf(fp, "private abbrev KK : SccKind := SccKind.keep\n");
    fprintf(fp, "private abbrev E {α} : Trie α := .empty\n");
    fprintf(fp, "private abbrev L {α} (a : α) : Trie α := .node (some a) .empty .empty\n");
    fprintf(fp, "private abbrev Z {α} (l r : Trie α) : Trie α := .node none l r\n");
    fprintf(fp, "private abbrev Z0 {α} (l : Trie α) : Trie α := .node none l .empty\n");
    fprintf(fp, "private abbrev Z1 {α} (r : Trie α) : Trie α := .node none .empty r\n");
    fprintf(fp, "private abbrev S {α} (a : α) (l r : Trie α) : Trie α := .node (some a) l r\n");
    fprintf(fp, "private abbrev C (rk : Nat) (kd : SccKind) (pot : Int) : NodeCert := ⟨rk, kd, pot⟩\n");
    fprintf(fp, "private abbrev C0 (rk : Nat) (kd : SccKind) : NodeCert := ⟨rk, kd, 0⟩\n");
    fprintf(fp, "private abbrev UB (p rho : Nat) (w : List Nat) : UnifiedState := ⟨p, rho, false, false, 0, w⟩\n");
    fprintf(fp, "private abbrev UF (p rho : Nat) (par : Bool) (mid : Nat) (w : List Nat) : UnifiedState :=\n");
    fprintf(fp, "  ⟨p, rho, true, par, mid, w⟩\n\n");

    auto emit_bool_list = [&](const vector<int>& v) {
        fputc('[', fp);
        for (size_t i = 0; i < v.size(); i++) fprintf(fp, "%s%s", i ? "," : "", v[i] ? "true" : "false");
        fputc(']', fp);
    };
    auto emit_mat = [&](const vector<vector<int>>& mat, int rows_n) {
        fputc('[', fp);
        for (int t = 0; t < rows_n; t++) {
            if (t) fputc(',', fp);
            fputc('[', fp);
            for (size_t j = 0; j < mat[t].size(); j++) fprintf(fp, "%s%d", j ? "," : "", mat[t][j]);
            fputc(']', fp);
        }
        fputc(']', fp);
    };

    string band_ref = (k_start == 1) ? (def_name + "_band") : (prev_ns + "." + def_name + "_band");
    string band_ok_ref = (k_start == 1) ? (def_name + "_band_ok") : (prev_ns + "." + def_name + "_band_ok");

    if (k_start == 1) {
        fprintf(fp, "def %s_band : BandSpec := {\n", def_name.c_str());
        fprintf(fp, "  b := %d, m := %d, T := %d, P := %d, LP := %d, isWire := %s,\n",
                B, m, T, P, LP, bd.is_wire ? "true" : "false");
        fprintf(fp, "  g := "); emit_bool_list(bd.g); fprintf(fp, ",\n");
        fprintf(fp, "  A := "); emit_bool_list(A); fprintf(fp, ",\n");
        fprintf(fp, "  rows := "); emit_mat(bd.rows, T); fprintf(fp, ",\n");
        fprintf(fp, "  cs := "); emit_mat(bd.cs, T); fprintf(fp, ",\n");
        fprintf(fp, "  ds := "); emit_mat(bd.ds, T); fprintf(fp, ",\n");
        fprintf(fp, "  dhs := "); emit_mat(bd.dhs, T); fprintf(fp, "\n}\n\n");
        fprintf(fp, "theorem %s_band_ok : bandSpecOK %s_band = true := by\n  decide +kernel\n\n",
                def_name.c_str(), def_name.c_str());
    }

    string allow_str = allowStat ? "true" : "false";

    for (int idx = k_start - 1; idx < k_end; idx++) {
        const auto& ld = levels[idx];
        int K = ld.K;
        string cert_name = def_name + "_cert_" + to_string(K);
        string next_name = def_name + "_next_" + to_string(K);

        fprintf(fp, "/-! ### Level K = %d (cand=%d, live0=%d, keep=%d, mult=%lld) -/\n\n",
                K, ld.cand_cnt, ld.live0_cnt, ld.keep_cnt, ld.mult);

        // Emit certTrie
        if (ld.certTrie.empty()) {
            fprintf(fp, "private def %s : Trie NodeCert := E\n\n", cert_name.c_str());
        } else {
            int sc = 0;
            emit_trie_split(fp, ld.certTrie, 0, cert_name, "Trie NodeCert", "private ",
                            CERT_SPLIT_LEAVES, sc, true, emit_cert_val);
        }

        // Emit nextTrie (non-private if K == k_end < K_proved so continuation module can chunk it!)
        string next_vis = (K == k_end && k_end < K_proved) ? "" : "private ";
        if (ld.nextTrie.empty()) {
            fprintf(fp, "%sdef %s : Trie UnifiedState := E\n\n", next_vis.c_str(), next_name.c_str());
        } else {
            int sc = 0;
            emit_trie_split(fp, ld.nextTrie, 0, next_name, "Trie UnifiedState", next_vis,
                            chunk_size, sc, true,
                            [&](FILE* f, const StateVal& sv){ emit_state_val(f, sv, m, bits); });
        }

        // Emit directLevelOK proof(s) for level K
        string ok_root = def_name + "_ok_" + to_string(K);
        if (K == 1) {
            if (Lphase <= chunk_size) {
                fprintf(fp, "private theorem %s : directLevelOK %s 1 %lld %s (initStates %s) %s %s = true := by\n",
                        ok_root.c_str(), band_ref.c_str(), ld.mult, allow_str.c_str(),
                        band_ref.c_str(), cert_name.c_str(), next_name.c_str());
                fprintf(fp, "  decide +kernel\n\n");
            } else {
                // Split initStates into chunks of size chunk_size via take/drop + directLevelOK_append
                vector<string> cthms;
                for (int off = 0; off < Lphase; off += chunk_size) {
                    int len = min(chunk_size, Lphase - off);
                    string cthm = ok_root + "_i" + to_string(off);
                    fprintf(fp, "private theorem %s : directLevelOK %s 1 %lld %s (((initStates %s).drop %d).take %d) %s %s = true := by\n",
                            cthm.c_str(), band_ref.c_str(), ld.mult, allow_str.c_str(),
                            band_ref.c_str(), off, len, cert_name.c_str(), next_name.c_str());
                    fprintf(fp, "  decide +kernel\n\n");
                    cthms.push_back(cthm);
                }
                fprintf(fp, "private theorem %s : directLevelOK %s 1 %lld %s (initStates %s) %s %s = true := by\n",
                        ok_root.c_str(), band_ref.c_str(), ld.mult, allow_str.c_str(),
                        band_ref.c_str(), cert_name.c_str(), next_name.c_str());
                fprintf(fp, "  have hsp : initStates %s = ", band_ref.c_str());
                for (size_t i = 0; i < cthms.size(); i++) {
                    int off = (int)i * chunk_size;
                    int len = min(chunk_size, Lphase - off);
                    fprintf(fp, "%s(((initStates %s).drop %d).take %d)", i ? " ++ " : "",
                            band_ref.c_str(), off, len);
                }
                fprintf(fp, " := by decide +kernel\n  rw [hsp");
                for (size_t i = 1; i < cthms.size(); i++) fprintf(fp, ", directLevelOK_append");
                for (const auto& cthm : cthms) fprintf(fp, ", %s", cthm.c_str());
                fprintf(fp, "]; rfl\n\n");
            }
        } else {
            const auto& prev_plan = levels[idx - 1].nextPlan;
            string prev_pfx = (K == k_start && k_start > 1) ? (prev_ns + ".") : "";
            assert(prev_plan.root_id >= 0);

            for (int i = 0; i < (int)prev_plan.nodes.size(); i++) {
                const auto& sn = prev_plan.nodes[i];
                string ref = prev_pfx + sn.name;
                string thm = (i == prev_plan.root_id) ? ok_root : (ok_root + "_c" + to_string(i));

                if (sn.is_leaf) {
                    fprintf(fp, "private theorem %s : directLevelOK %s %d %lld %s %s.toList %s %s = true := by\n",
                            thm.c_str(), band_ref.c_str(), K, ld.mult, allow_str.c_str(),
                            ref.c_str(), cert_name.c_str(), next_name.c_str());
                    fprintf(fp, "  decide +kernel\n\n");
                } else {
                    string lref = (sn.left_id >= 0) ? (prev_pfx + prev_plan.nodes[sn.left_id].name) : "";
                    string rref = (sn.right_id >= 0) ? (prev_pfx + prev_plan.nodes[sn.right_id].name) : "";
                    string lthm = (sn.left_id >= 0) ? (ok_root + "_c" + to_string(sn.left_id)) : "";
                    string rthm = (sn.right_id >= 0) ? (ok_root + "_c" + to_string(sn.right_id)) : "";
                    if (!sn.has_val) {
                        if (sn.left_id >= 0 && sn.right_id < 0) {
                            fprintf(fp, "private theorem %s : directLevelOK %s %d %lld %s %s.toList %s %s = true := by\n",
                                    thm.c_str(), band_ref.c_str(), K, ld.mult, allow_str.c_str(),
                                    ref.c_str(), cert_name.c_str(), next_name.c_str());
                            fprintf(fp, "  rw [show %s.toList = %s.toList ++ [] from rfl, List.append_nil]\n",
                                    ref.c_str(), lref.c_str());
                            fprintf(fp, "  exact %s\n\n", lthm.c_str());
                        } else if (sn.left_id < 0 && sn.right_id >= 0) {
                            fprintf(fp, "private theorem %s : directLevelOK %s %d %lld %s %s.toList %s %s = true :=\n  %s\n\n",
                                    thm.c_str(), band_ref.c_str(), K, ld.mult, allow_str.c_str(),
                                    ref.c_str(), cert_name.c_str(), next_name.c_str(), rthm.c_str());
                        } else {
                            fprintf(fp, "private theorem %s : directLevelOK %s %d %lld %s %s.toList %s %s = true := by\n",
                                    thm.c_str(), band_ref.c_str(), K, ld.mult, allow_str.c_str(),
                                    ref.c_str(), cert_name.c_str(), next_name.c_str());
                            fprintf(fp, "  rw [show %s.toList = %s.toList ++ %s.toList from rfl, directLevelOK_append, %s, %s]; rfl\n\n",
                                    ref.c_str(), lref.c_str(), rref.c_str(), lthm.c_str(), rthm.c_str());
                        }
                    } else {
                        string vthm = thm + "_v";
                        fprintf(fp, "private theorem %s : directLevelOK %s %d %lld %s [",
                                vthm.c_str(), band_ref.c_str(), K, ld.mult, allow_str.c_str());
                        emit_state_val(fp, sn.val, m, bits);
                        fprintf(fp, "] %s %s = true := by\n  decide +kernel\n\n",
                                cert_name.c_str(), next_name.c_str());
                        fprintf(fp, "private theorem %s : directLevelOK %s %d %lld %s %s.toList %s %s = true := by\n",
                                thm.c_str(), band_ref.c_str(), K, ld.mult, allow_str.c_str(),
                                ref.c_str(), cert_name.c_str(), next_name.c_str());
                        if (sn.left_id >= 0 && sn.right_id >= 0) {
                            fprintf(fp, "  rw [show %s.toList = [", ref.c_str());
                            emit_state_val(fp, sn.val, m, bits);
                            fprintf(fp, "] ++ (%s.toList ++ %s.toList) from rfl, directLevelOK_append, directLevelOK_append, %s, %s, %s]; rfl\n\n",
                                    lref.c_str(), rref.c_str(), vthm.c_str(), lthm.c_str(), rthm.c_str());
                        } else if (sn.left_id >= 0) {
                            fprintf(fp, "  rw [show %s.toList = [", ref.c_str());
                            emit_state_val(fp, sn.val, m, bits);
                            fprintf(fp, "] ++ (%s.toList ++ []) from rfl, List.append_nil, directLevelOK_append, %s, %s]; rfl\n\n",
                                    lref.c_str(), vthm.c_str(), lthm.c_str());
                        } else {
                            fprintf(fp, "  rw [show %s.toList = [", ref.c_str());
                            emit_state_val(fp, sn.val, m, bits);
                            fprintf(fp, "] ++ %s.toList from rfl, directLevelOK_append, %s, %s]; rfl\n\n",
                                    rref.c_str(), vthm.c_str(), rthm.c_str());
                        }
                    }
                }
            }
        }
    }

    // Chain `directLevel_trace_step` theorems!
    if (k_end < K_proved) {
        // Export intermediate level theorem for continuation module
        fprintf(fp, "theorem %s_level_%d (tr : UnifiedOrbitTrace %s)\n",
                def_name.c_str(), k_end, band_ref.c_str());
        if (allowStat) {
            fprintf(fp, "    (hGrow : ∀ B, ∃ t0, ∀ t, t0 ≤ t → B ≤ tr.x t)\n");
        }
        fprintf(fp, "    : ∃ t0, ∀ t, t0 ≤ t → tr.stateAt %d t ∈ %s_next_%d.toList := by\n",
                k_end, def_name.c_str(), k_end);
        if (k_start == 1) {
            fprintf(fp, "  have h0 := directLevel_trace_init %s %s tr\n", band_ref.c_str(), band_ok_ref.c_str());
        } else {
            fprintf(fp, "  have h%d := %s.%s_level_%d tr%s\n",
                    k_start - 1, prev_ns.c_str(), def_name.c_str(), k_start - 1,
                    allowStat ? " hGrow" : "");
        }
        for (int idx = k_start - 1; idx < k_end; idx++) {
            int K = levels[idx].K;
            string prev_list = (K == 1) ? ("(initStates " + band_ref + ")")
                             : ((K == k_start && k_start > 1 ? prev_ns + "." : "") + def_name + "_next_" + to_string(K - 1) + ".toList");
            string grow_arg = allowStat ? "(fun _ => hGrow)" : "(fun h => by simp at h)";
            fprintf(fp, "  have h%d := directLevel_trace_step %s %s %s tr %s %d %lld %s %s_cert_%d %s_next_%d %s_ok_%d h%d\n",
                    K, band_ref.c_str(), band_ok_ref.c_str(), allow_str.c_str(), grow_arg.c_str(),
                    K - 1, levels[idx].mult, prev_list.c_str(),
                    def_name.c_str(), K, def_name.c_str(), K, def_name.c_str(), K, K - 1);
        }
        fprintf(fp, "  exact h%d\n\n", k_end);
    } else {
        // Final module: prove the end-to-end RAA no-go theorem on `Nat`!
        if (!allowStat) {
            fprintf(fp, "theorem %s_no_raa_orbit (N0 : Nat) : ¬ HasLeftBandOrbit %s N0 := by\n",
                    def_name.c_str(), band_ref.c_str());
            fprintf(fp, "  rintro ⟨hOrb⟩\n");
        } else {
            fprintf(fp, "theorem %s_no_growing_raa_orbit (N0 : Nat) (hOrb : LeftBandOrbit %s N0)\n",
                    def_name.c_str(), band_ref.c_str());
            fprintf(fp, "    (hGrow : ∀ B, ∃ t0, ∀ t, t0 ≤ t → B ≤ hOrb.x t) : False := by\n");
        }
        fprintf(fp, "  let tr := raa_orbit_to_trace %s %s N0 hOrb\n", band_ref.c_str(), band_ok_ref.c_str());
        if (k_start == 1) {
            fprintf(fp, "  have h0 := directLevel_trace_init %s %s tr\n", band_ref.c_str(), band_ok_ref.c_str());
        } else {
            fprintf(fp, "  have h%d := %s.%s_level_%d tr%s\n",
                    k_start - 1, prev_ns.c_str(), def_name.c_str(), k_start - 1,
                    allowStat ? " hGrow" : "");
        }
        for (int idx = k_start - 1; idx < k_end; idx++) {
            int K = levels[idx].K;
            string prev_list = (K == 1) ? ("(initStates " + band_ref + ")")
                             : ((K == k_start && k_start > 1 ? prev_ns + "." : "") + def_name + "_next_" + to_string(K - 1) + ".toList");
            string grow_arg = allowStat ? "(fun _ => hGrow)" : "(fun h => by simp at h)";
            fprintf(fp, "  have h%d := directLevel_trace_step %s %s %s tr %s %d %lld %s %s_cert_%d %s_next_%d %s_ok_%d h%d\n",
                    K, band_ref.c_str(), band_ok_ref.c_str(), allow_str.c_str(), grow_arg.c_str(),
                    K - 1, levels[idx].mult, prev_list.c_str(),
                    def_name.c_str(), K, def_name.c_str(), K, def_name.c_str(), K, K - 1);
        }
        fprintf(fp, "  exact directLevel_trace_empty h%d\n\n", k_end);
    }

    fprintf(fp, "end %s\n", mod_name.c_str());
    if (k_end == K_proved) {
        fprintf(fp, "\n#print axioms %s.%s_%s\n", mod_name.c_str(), def_name.c_str(),
                allowStat ? "no_growing_raa_orbit" : "no_raa_orbit");
    }
    fclose(fp);

    FILE* fsz = fopen(out_path.c_str(), "rb");
    fseek(fsz, 0, SEEK_END);
    long fbytes = ftell(fsz);
    fclose(fsz);
    printf("Wrote Lean literal-Trie witness %s (K=%d..%d / %d, %.1f KB)!\n",
           out_path.c_str(), k_start, k_end, K_proved, fbytes / 1024.0);
    return 0;
}

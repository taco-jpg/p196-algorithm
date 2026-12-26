// CEGAR Adaptive-Depth 19-ary WTrie Lean 4 Certificate Generator for Base-10 9-Wires
// Matches P196/Bands/MovingWall/NineWireCore.lean bit-for-bit!
// Instead of expanding all leaves uniformly to depth K, expands ONLY leaves on negative cycles
// (minimal-depth leaves on discovered negative cycles for ratio num/den)!
#include <bits/stdc++.h>
using namespace std;

struct WireSpec {
    int D;
    vector<int> G, E;
};

static inline bool validW0(int e, int w0) {
    return e == 0 ? (w0 >= 10 && w0 <= 18) : (w0 <= 8);
}

static vector<pair<int, vector<int>>> wireStep(const WireSpec& S, int tau, const vector<int>& w) {
    if (w.empty()) return {{0, {}}};
    int e = S.E[tau];
    if (!validW0(e, w[0])) return {};
    int K = w.size();
    int g = S.G[tau], ntau = (tau + 1) % S.D, en = S.E[ntau];
    vector<int> lo(K);
    int al = e;
    for (int i = 0; i < K; i++) { int v = w[i] + al; lo[i] = v % 10; al = v / 10; }
    vector<pair<int, vector<int>>> out;
    for (int bK = 0; bK <= 1; bK++) {
        vector<int> hi(K);
        int be = bK;
        for (int i = K - 1; i >= 0; i--) { int v = w[i] + be; hi[i] = v % 10; be = v / 10; }
        if (be != 1 - e) continue;
        vector<int> nxt(K);
        for (int i = 0; i < K; i++)
            nxt[i] = (g == 0) ? (lo[i] + hi[i]) : (lo[i] + (i == 0 ? 9 * e : hi[i - 1]));
        int dx = 0;
        while (dx < K && nxt[dx] == 9) dx++;
        if (dx == K) out.push_back({K, {}});
        else if (validW0(en, nxt[dx])) out.push_back({dx, vector<int>(nxt.begin() + dx, nxt.end())});
    }
    return out;
}

struct Node {
    int kind; // 0 = dead, 1 = live, 2 = node
    int val;  // rank if dead, pot if live
    bool hasLive;
    int maxRank;
    int minPot;
    int kids[19];
    vector<int> path;
    int tau;
};

struct TrieSet {
    int D;
    vector<Node> nodes;
    vector<int> roots;

    int new_dead(int r, int tau, const vector<int>& p) {
        int id = nodes.size();
        Node nd{0, r, false, r, 0, {}, p, tau};
        nodes.push_back(move(nd));
        return id;
    }
    int new_live(int pot, int tau, const vector<int>& p) {
        int id = nodes.size();
        Node nd{1, pot, true, 0, pot, {}, p, tau};
        nodes.push_back(move(nd));
        return id;
    }
    int new_node(int tau, const vector<int>& p) {
        int id = nodes.size();
        Node nd{2, 0, false, 0, 0, {}, p, tau};
        for (int i = 0; i < 19; i++) nd.kids[i] = -1;
        nodes.push_back(move(nd));
        return id;
    }
    int lookup(int root, const vector<int>& pref) const {
        int cur = root;
        for (int x : pref) {
            if (nodes[cur].kind != 2) return cur;
            cur = nodes[cur].kids[x];
        }
        return cur;
    }
    void recompute_summaries(int id) {
        auto& nd = nodes[id];
        if (nd.kind == 0) { nd.hasLive = false; nd.maxRank = nd.val; nd.minPot = 0; return; }
        if (nd.kind == 1) { nd.hasLive = true; nd.maxRank = 0; nd.minPot = nd.val; return; }
        bool hl = false;
        int mr = 0, mp = INT_MAX;
        for (int i = 0; i < 19; i++) {
            recompute_summaries(nd.kids[i]);
            const auto& c = nodes[nd.kids[i]];
            if (c.hasLive) { hl = true; mp = min(mp, c.minPot); }
            else mr = max(mr, c.maxRank);
        }
        nd.hasLive = hl;
        nd.maxRank = hl ? 0 : mr;
        nd.minPot = hl ? mp : 0;
    }
    void recompute_all() {
        for (int t = 0; t < D; t++) recompute_summaries(roots[t]);
    }
    void collect_leaves(int id, vector<int>& out) const {
        if (nodes[id].kind != 2) { out.push_back(id); return; }
        for (int i = 0; i < 19; i++) collect_leaves(nodes[id].kids[i], out);
    }
    bool edge_ok(int num, int den, int tNext, int src_id, const pair<int, vector<int>>& o) const {
        int sub = lookup(tNext, o.second);
        const auto& sc = nodes[src_id];
        const auto& sb = nodes[sub];
        if (sc.kind == 0) return !sb.hasLive && sb.maxRank < sc.val;
        if (sc.kind == 1) return sb.hasLive ? (sc.val + num <= den * o.first + sb.minPot) : true;
        return false;
    }
    bool verify_all(const WireSpec& S, int K, int M, int num, int den) const {
        for (int t = 0; t < D; t++) {
            int tNext = roots[(t + 1) % D];
            function<bool(int, int)> chk = [&](int id, int dep) -> bool {
                const auto& nd = nodes[id];
                if (nd.kind == 0) {
                    if (nd.hasLive || nd.maxRank != nd.val || nd.minPot != 0) return false;
                    for (auto& o : wireStep(S, t, nd.path))
                        if (!edge_ok(num, den, tNext, id, o)) return false;
                    return true;
                }
                if (nd.kind == 1) {
                    if (!nd.hasLive || nd.minPot != nd.val || nd.val > M) return false;
                    for (auto& o : wireStep(S, t, nd.path))
                        if (!edge_ok(num, den, tNext, id, o)) return false;
                    return true;
                }
                if (dep >= K) return false;
                for (int i = 0; i < 19; i++) {
                    const auto& c = nodes[nd.kids[i]];
                    if (c.hasLive) {
                        if (!nd.hasLive || nd.minPot > c.minPot) return false;
                    } else {
                        if (!nd.hasLive && c.maxRank > nd.maxRank) return false;
                    }
                    if (!chk(nd.kids[i], dep + 1)) return false;
                }
                return true;
            };
            if (!chk(roots[t], 0)) return false;
        }
        return true;
    }
    void emit_lean_node(FILE* f, int id) const {
        const auto& nd = nodes[id];
        if (nd.kind == 0) { fprintf(f, ".dead %d", nd.val); return; }
        if (nd.kind == 1) { fprintf(f, ".live %d", nd.val); return; }
        fprintf(f, ".node %s %d %d [", nd.hasLive ? "true" : "false", nd.maxRank, nd.minPot);
        for (int i = 0; i < 19; i++) {
            if (i) fprintf(f, ",");
            emit_lean_node(f, nd.kids[i]);
        }
        fprintf(f, "]");
    }
};

int main(int argc, char** argv) {
    if (argc < 7) {
        fprintf(stderr, "Usage: %s G_str E_str Kmax num den out_lean [module_name] [split_mode=0]\n", argv[0]);
        return 1;
    }
    string gstr = argv[1], estr = argv[2];
    int Kmax = atoi(argv[3]), num = atoi(argv[4]), den = atoi(argv[5]);
    string out_lean = argv[6];
    string mod_name = (argc >= 8) ? argv[7] : "WireNoGo";
    int split_mode = (argc >= 9) ? atoi(argv[8]) : 0; // 0: min-depth on neg cycle; 1: all < Kmax on neg cycle

    WireSpec S; S.D = gstr.size(); S.G.resize(S.D); S.E.resize(S.D);
    for (int t = 0; t < S.D; t++) { S.G[t] = gstr[t] - '0'; S.E[t] = estr[t] - '0'; }

    TrieSet T; T.D = S.D; T.roots.resize(S.D);
    for (int t = 0; t < S.D; t++) {
        T.roots[t] = T.new_node(t, {});
        for (int w0 = 0; w0 < 19; w0++) {
            int cid = validW0(S.E[t], w0) ? T.new_live(0, t, {w0}) : T.new_dead(0, t, {w0});
            T.nodes[T.roots[t]].kids[w0] = cid;
        }
    }
    T.recompute_all();

    auto peel_dead = [&]() {
        int peeled = 0;
        while (true) {
            vector<int> leaves;
            for (int t = 0; t < S.D; t++) T.collect_leaves(T.roots[t], leaves);
            vector<pair<int, int>> to_die;
            for (int id : leaves) {
                if (T.nodes[id].kind != 1) continue;
                int t = T.nodes[id].tau;
                int tNext = T.roots[(t + 1) % S.D];
                auto outs = wireStep(S, t, T.nodes[id].path);
                bool all_dead = true;
                int mr = -1;
                for (auto& o : outs) {
                    int sub = T.lookup(tNext, o.second);
                    if (T.nodes[sub].hasLive) { all_dead = false; break; }
                    mr = max(mr, T.nodes[sub].maxRank);
                }
                if (all_dead) to_die.push_back({id, mr + 1});
            }
            if (to_die.empty()) break;
            for (auto& [id, r] : to_die) { T.nodes[id].kind = 0; T.nodes[id].val = r; peeled++; }
            T.recompute_all();
        }
        return peeled;
    };

    auto expand_leaf = [&](int id) {
        if (T.nodes[id].kind != 1) return;
        int t = T.nodes[id].tau;
        vector<int> path = T.nodes[id].path;
        T.nodes[id].kind = 2;
        for (int x = 0; x < 19; x++) {
            vector<int> cp = path; cp.push_back(x);
            int cid = T.new_live(0, t, cp);
            T.nodes[id].kids[x] = cid;
        }
    };

    vector<int> live_ids;
    vector<long long> phi;
    int max_dep_used = 1;

    for (int round = 1; ; round++) {
        peel_dead();
        vector<int> leaves;
        for (int t = 0; t < S.D; t++) T.collect_leaves(T.roots[t], leaves);
        live_ids.clear();
        unordered_map<int, int> id_to_idx;
        for (int id : leaves) {
            if (T.nodes[id].kind == 1) {
                id_to_idx[id] = live_ids.size();
                live_ids.push_back(id);
            }
        }
        int NLIVE = live_ids.size();
        if (NLIVE == 0) {
            printf("Round %d: ALL DEAD! (leaves=%zu)\n", round, leaves.size());
            phi.clear();
            break;
        }

        // Precompute wireStep outputs
        vector<vector<pair<int, int>>> live_outs(NLIVE);
        for (int i = 0; i < NLIVE; i++) {
            int id = live_ids[i];
            int t = T.nodes[id].tau;
            int tNext = T.roots[(t + 1) % S.D];
            for (auto& o : wireStep(S, t, T.nodes[id].path)) {
                int sub = T.lookup(tNext, o.second);
                if (T.nodes[sub].hasLive) live_outs[i].push_back({o.first, sub});
            }
        }

        // Bellman-Ford with witness leaf pointers!
        phi.assign(NLIVE, 0);
        vector<int> best_nxt(NLIVE, -1); // index in 0..NLIVE-1
        vector<long long> node_mp(T.nodes.size(), 0);
        vector<int> node_arg(T.nodes.size(), -1);

        function<void(int)> upd_mp = [&](int id) {
            const auto& nd = T.nodes[id];
            if (nd.kind == 0) { node_mp[id] = 0; node_arg[id] = -1; return; }
            if (nd.kind == 1) {
                int idx = id_to_idx[id];
                node_mp[id] = phi[idx];
                node_arg[id] = idx;
                return;
            }
            long long mp = (1LL << 60);
            int arg = -1;
            for (int i = 0; i < 19; i++) {
                upd_mp(nd.kids[i]);
                if (T.nodes[nd.kids[i]].hasLive && node_mp[nd.kids[i]] < mp) {
                    mp = node_mp[nd.kids[i]];
                    arg = node_arg[nd.kids[i]];
                }
            }
            node_mp[id] = nd.hasLive ? mp : 0;
            node_arg[id] = nd.hasLive ? arg : -1;
        };

        bool pot_ok = false;
        int bf_limit = min(NLIVE + 5, 2500);
        vector<int> last_updated;
        for (int it = 0; it < bf_limit; it++) {
            for (int t = 0; t < S.D; t++) upd_mp(T.roots[t]);
            bool chg = false;
            last_updated.clear();
            for (int i = 0; i < NLIVE; i++) {
                long long best = phi[i];
                int nxt = best_nxt[i];
                for (auto& [dx, sub] : live_outs[i]) {
                    long long cand = node_mp[sub] + (long long)den * dx - num;
                    if (cand < best) { best = cand; nxt = node_arg[sub]; }
                }
                if (best < phi[i]) {
                    phi[i] = best;
                    best_nxt[i] = nxt;
                    chg = true;
                    last_updated.push_back(i);
                }
            }
            if (!chg) { pot_ok = true; break; }
            // Check early if best_nxt already has a negative cycle!
            if (it >= 25 && (it % 15 == 0)) {
                // Probe from last_updated
                vector<int> mark(NLIVE, 0);
                int found_cyc = 0;
                for (int s : last_updated) {
                    if (mark[s]) continue;
                    int cur = s;
                    vector<int> trail;
                    while (cur != -1 && mark[cur] == 0) {
                        mark[cur] = 1;
                        trail.push_back(cur);
                        cur = best_nxt[cur];
                    }
                    if (cur != -1 && mark[cur] == 1) {
                        found_cyc = 1;
                        break;
                    }
                    for (int u : trail) mark[u] = 2;
                }
                if (found_cyc) break;
            }
        }
        if (pot_ok) {
            printf("CONVERGED at round %d! leaves=%zu live=%d\n", round, leaves.size(), NLIVE);
            break;
        }

        // Extract ALL distinct negative cycles in the witness graph best_nxt!
        vector<int> mark(NLIVE, 0);
        set<int> to_expand;
        int ncyc = 0;
        for (int s : last_updated) {
            if (mark[s]) continue;
            int cur = s;
            vector<int> trail;
            while (cur != -1 && mark[cur] == 0) {
                mark[cur] = 1;
                trail.push_back(cur);
                cur = best_nxt[cur];
            }
            if (cur != -1 && mark[cur] == 1) {
                // Found a cycle starting at cur!
                vector<int> cyc;
                int u = cur;
                do { cyc.push_back(u); u = best_nxt[u]; } while (u != cur);
                ncyc++;
                int min_d = INT_MAX;
                for (int idx : cyc) {
                    int dep = (int)T.nodes[live_ids[idx]].path.size();
                    if (dep < Kmax) min_d = min(min_d, dep);
                }
                for (int idx : cyc) {
                    int id = live_ids[idx];
                    int dep = (int)T.nodes[id].path.size();
                    if (dep < Kmax && (split_mode == 1 || dep == min_d)) {
                        to_expand.insert(id);
                    }
                }
            }
            for (int u : trail) mark[u] = 2;
        }

        if (to_expand.empty()) {
            // Fallback: expand shallowest nodes in last_updated
            int min_d = INT_MAX;
            for (int idx : last_updated) {
                int dep = (int)T.nodes[live_ids[idx]].path.size();
                if (dep < Kmax) min_d = min(min_d, dep);
            }
            if (min_d == INT_MAX) {
                printf("FAILED: negative cycle persists at Kmax=%d! (leaves=%zu, live=%d)\n",
                       Kmax, leaves.size(), NLIVE);
                return 2;
            }
            for (int idx : last_updated) {
                int id = live_ids[idx];
                if ((int)T.nodes[id].path.size() == min_d) to_expand.insert(id);
            }
        }

        if (round <= 15 || round % 20 == 0) {
            printf("Round %3d: leaves=%6zu live=%5d cycs=%3d expanding=%4zu\n",
                   round, leaves.size(), NLIVE, ncyc, to_expand.size());
            fflush(stdout);
        }
        for (int id : to_expand) {
            max_dep_used = max(max_dep_used, (int)T.nodes[id].path.size() + 1);
            expand_leaf(id);
        }
        T.recompute_all();
    }

    // Shift potential
    int M = 0;
    if (!live_ids.empty()) {
        long long pmin = *min_element(phi.begin(), phi.end());
        long long pmax = *max_element(phi.begin(), phi.end());
        M = (int)(pmax - pmin);
        for (size_t i = 0; i < live_ids.size(); i++) T.nodes[live_ids[i]].val = (int)(phi[i] - pmin);
    }
    T.recompute_all();

    // Lossless dead + live compression and exact dead rank recomputation!
    for (int pass = 0; pass < max_dep_used; pass++) {
        int c_this = 0;
        function<void(int)> comp_dead = [&](int id) {
            if (T.nodes[id].kind != 2) return;
            for (int i = 0; i < 19; i++) comp_dead(T.nodes[id].kids[i]);
            if (T.nodes[id].path.empty()) return;
            auto& nd = T.nodes[id];
            if (!nd.hasLive) {
                int t = nd.tau, tNext = T.roots[(t + 1) % S.D];
                bool ok = true;
                for (auto& o : wireStep(S, t, nd.path)) {
                    int sub = T.lookup(tNext, o.second);
                    if (T.nodes[sub].hasLive) { ok = false; break; }
                }
                if (ok) { nd.kind = 0; nd.val = 0; c_this++; }
            }
        };
        for (int t = 0; t < S.D; t++) comp_dead(T.roots[t]);
        T.recompute_all();
        if (c_this == 0) break;
    }
    {
        vector<int> all_l;
        for (int t = 0; t < S.D; t++) T.collect_leaves(T.roots[t], all_l);
        vector<int> dead_l;
        for (int id : all_l) if (T.nodes[id].kind == 0) { T.nodes[id].val = 0; dead_l.push_back(id); }
        T.recompute_all();
        for (int it = 0; it < 10000; it++) {
            bool chg = false;
            for (int id : dead_l) {
                int t = T.nodes[id].tau, tNext = T.roots[(t + 1) % S.D];
                int need = 0;
                for (auto& o : wireStep(S, t, T.nodes[id].path)) {
                    int sub = T.lookup(tNext, o.second);
                    need = max(need, T.nodes[sub].maxRank + 1);
                }
                if (need > T.nodes[id].val) { T.nodes[id].val = need; chg = true; }
            }
            if (!chg) break;
            T.recompute_all();
        }
    }
    for (int pass = 0; pass < max_dep_used; pass++) {
        int c_this = 0;
        function<void(int)> comp_live = [&](int id) {
            if (T.nodes[id].kind != 2) return;
            for (int i = 0; i < 19; i++) comp_live(T.nodes[id].kids[i]);
            if (T.nodes[id].path.empty()) return;
            auto& nd = T.nodes[id];
            int p0 = -1;
            bool unif = true;
            for (int i = 0; i < 19; i++) {
                const auto& c = T.nodes[nd.kids[i]];
                if (c.kind != 1) { unif = false; break; }
                if (p0 == -1) p0 = c.val;
                else if (c.val != p0) { unif = false; break; }
            }
            if (unif) {
                int t = nd.tau, tNext = T.roots[(t + 1) % S.D];
                bool ok = true;
                for (auto& o : wireStep(S, t, nd.path)) {
                    int sub = T.lookup(tNext, o.second);
                    if (T.nodes[sub].hasLive && p0 + num > den * o.first + T.nodes[sub].minPot) { ok = false; break; }
                }
                if (ok) { nd.kind = 1; nd.val = p0; c_this++; }
            }
        };
        for (int t = 0; t < S.D; t++) comp_live(T.roots[t]);
        T.recompute_all();
        if (c_this == 0) break;
    }

    vector<int> final_leaves;
    for (int t = 0; t < S.D; t++) T.collect_leaves(T.roots[t], final_leaves);
    int flive = 0, fdead = 0;
    for (int id : final_leaves) { if (T.nodes[id].kind == 1) flive++; else fdead++; }
    printf("FINAL CEGAR TRIE (K=%d, ratio=%d/%d, M=%d): leaves=%zu (live=%d, dead=%d)\n",
           max_dep_used, num, den, M, final_leaves.size(), flive, fdead);

    bool vok = T.verify_all(S, max_dep_used, M, num, den);
    printf("Independent wireCertOK mirror check: %s\n", vok ? "PASS" : "FAIL");
    if (!vok) return 3;

    if (out_lean == "NONE") return 0;

    int Ssum = 0; for (int x : S.G) Ssum += x;
    bool strict = (long long)den * Ssum < 2LL * S.D * num;
    FILE* f = fopen(out_lean.c_str(), "w");
    fprintf(f, "import P196.Bands.MovingWall.NineWireCore\n\n");
    fprintf(f, "/-!\n# Machine-Checked All-Time Base-10 9-Wire Certificate (%s)\n\n", mod_name.c_str());
    fprintf(f, "* Clock `G = %s` (`D = %d`, `S = %d`), wire carry `E = %s`\n", gstr.c_str(), S.D, Ssum, estr.c_str());
    fprintf(f, "* Adaptive-depth CEGAR window `K = %d`, ratio `%d/%d`, potential span `[0, %d]`\n", max_dep_used, num, den, M);
    fprintf(f, "* Compact 19-ary decision trie: %zu leaves (%d live, %d dead)\n-/\n\n", final_leaves.size(), flive, fdead);
    fprintf(f, "namespace MovingWall.%s\n\n", mod_name.c_str());
    fprintf(f, "open Agent120.Neutral MovingWall.NineWire\n\n");
    fprintf(f, "def wireG : List Nat := [");
    for (int i = 0; i < S.D; i++) fprintf(f, "%s%d", i ? "," : "", S.G[i]);
    fprintf(f, "]\ndef wireE : List Nat := [");
    for (int i = 0; i < S.D; i++) fprintf(f, "%s%d", i ? "," : "", S.E[i]);
    fprintf(f, "]\n\n");
    for (int t = 0; t < S.D; t++) {
        fprintf(f, "def trie%d : WTrie :=\n  ", t);
        T.emit_lean_node(f, T.roots[t]);
        fprintf(f, "\n\n");
    }
    fprintf(f, "def roots : List WTrie := [");
    for (int t = 0; t < S.D; t++) fprintf(f, "%strie%d", t ? ", " : "", t);
    fprintf(f, "]\n\n");
    for (int t = 0; t < S.D; t++) {
        int nt = (t + 1) % S.D;
        fprintf(f, "theorem phase%d_ok : summaryOK trie%d && depthOK %d trie%d && maxPotOK %d trie%d && "
                   "checkLeaves wireG wireE %d %d %d trie%d trie%d [] = true := by decide +kernel\n",
                t, t, max_dep_used, t, M, t, num, den, t, nt, t);
    }
    fprintf(f, "\ntheorem cert_ok : wireCertOK wireG wireE %d %d %d %d roots = true := by\n", max_dep_used, M, num, den);
    fprintf(f, "  simp only [wireCertOK, wireG, wireE, roots, List.length, List.all_eq_true, List.mem_range,\n"
               "    Bool.and_eq_true, decide_eq_true_eq]\n");
    fprintf(f, "  refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, ?_⟩\n");
    fprintf(f, "  intro tau htau\n");
    fprintf(f, "  have h : tau = 0");
    for (int t = 1; t < S.D; t++) fprintf(f, " ∨ tau = %d", t);
    fprintf(f, " := by omega\n");
    fprintf(f, "  rcases h with rfl");
    for (int t = 1; t < S.D; t++) fprintf(f, " | rfl");
    fprintf(f, "\n");
    for (int t = 0; t < S.D; t++) {
        fprintf(f, "  · simpa [Bool.and_eq_true] using phase%d_ok\n", t);
    }
    fprintf(f, "\n");
    if (strict) {
        fprintf(f, "/-- **All-Time Impossibility (`%s`):** NO base-10 integer `n > 0` can sustain this\n"
                   "9-wire for all time with the front staying inside the left half `2 * x t ≤ len(n_t)`. -/\n", mod_name.c_str());
        fprintf(f, "theorem no_sustained_wire {n tau0 : Nat} {x : Nat → Nat}\n"
                   "    (h : SustainsNineWire wireG wireE %d n tau0 x)\n"
                   "    (hhalf : ∀ t, 2 * x t ≤ (digits 10 (orbit 10 n t)).length) : False :=\n", max_dep_used);
        fprintf(f, "  no_sustained_wire_of_strict cert_ok (by decide) h hhalf\n\n");
    } else {
        fprintf(f, "/-- **All-Time Bounded-Gap Theorem (`%s`):** For EVERY base-10 integer `n > 0`\n"
                   "sustaining this 9-wire (from any phase `tau0`, covering all cyclic rotations), the\n"
                   "half-width gap from front `x T` to centre is uniformly bounded for all `T : Nat`.\n"
                   "In particular, no moving wall with growing inner region (`β > 0`) can exist. -/\n", mod_name.c_str());
        fprintf(f, "theorem half_gap_bounded {n tau0 : Nat} {x : Nat → Nat}\n"
                   "    (h : SustainsNineWire wireG wireE %d n tau0 x) :\n"
                   "    ∀ T : Nat,\n"
                   "      %d * (wireG.length * (digits 10 (orbit 10 n T)).length) ≤\n"
                   "        %d * (2 * wireG.length * x T) +\n"
                   "          %d * wireG.length * ((digits 10 n).length + sumList wireG) + 2 * wireG.length * %d :=\n",
                max_dep_used, den, den, den, M);
        fprintf(f, "  wire_half_gap_bounded_of_eq cert_ok (by decide) h\n\n");
    }
    fprintf(f, "end MovingWall.%s\n", mod_name.c_str());
    fclose(f);
    printf("Wrote %s successfully!\n", out_lean.c_str());
    return 0;
}

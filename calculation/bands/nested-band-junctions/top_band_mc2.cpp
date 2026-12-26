// top_band_mc2.cpp -- Fast twist-deduplicated exact top-anchored relaxation below absorbing band V.
//
// Improvements over top_band_mc.cpp:
//   1. Exact twist-orbit deduplication of jE in stat mode (if V[t0] == shift^sh(V[0]) with p | t0,
//      then jE and (jE + sh) % sV have isomorphic R^V_stat_K graphs; verified explicitly).
//   2. Optional COMPLEMENT symmetry check (if V[t0] == (BS-1) - shift^sh(V[0]) with p | t0,
//      same isomorphism; verified explicitly).
//   3. Compact per-K trajectory output on request.
//   4. Also supports mode = "stat_all" (stationary) and "shift" (moving upper envelope, Bud >= 1).
//
// Usage:
//   top_band_mc2 BASE CLKSTR ROW_CSV MODE BUD KMAX THREADS [MAXCAND]
//   top_band_mc2 batch BASE CLKSTR BANDFILE MODE BUD KMAX THREADS [MAXCAND]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

static const u32 EMPTYS = 0xFFFFFFFFu;
static const u32 SHIFT_BIT = 0x80000000u;
static const u32 WAIT0_BIT = 0x40000000u;
static const u32 NODE_MASK = 0x3FFFFFFFu;

static void die(const char *s) {
  fprintf(stderr, "FATAL %s\n", s);
  exit(3);
}
static inline int md(int a, int b) { return ((a % b) + b) % b; }

struct BandData {
  int BASE = 10, BS = 19, p = 0, T = 0, sV = 0;
  vector<int> clk;
  vector<vector<int>> V, UP, DN, EV, RV;
  vector<vector<array<int, 2>>> AOK_TAIL, EV0;
  vector<vector<int>> DIN;
  vector<int> jE_reps; // one representative jE per symmetry orbit (stat mode)

  bool init(int base_, const string &clk_str, const vector<int> &row0) {
    BASE = base_;
    BS = 2 * BASE - 1;
    p = (int)clk_str.size();
    sV = (int)row0.size();
    vector<int> cl(p);
    for (int i = 0; i < p; i++) cl[i] = clk_str[i] - '0';

    V.clear(); UP.clear(); DN.clear(); EV.clear(); RV.clear();
    vector<int> cur = row0;
    for (int step = 0; step < 4000; step++) {
      int up_res[2], dn_res[2];
      for (int st = 0; st < 2; st++) {
        int a = st;
        for (int i = 0; i < 4 * sV; i++) a = (cur[i % sV] + a >= BASE);
        up_res[st] = a;
      }
      if (up_res[0] != up_res[1]) return false;
      vector<int> up(sV), ev(sV);
      int a = up_res[0];
      for (int j = 0; j < sV; j++) {
        up[j] = a;
        ev[j] = (cur[j] + a) % BASE;
        a = (cur[j] + a >= BASE);
      }
      if (a != up_res[0]) return false;

      for (int st = 0; st < 2; st++) {
        int b = st;
        for (int i = 0; i < 4 * sV; i++) {
          int x = sV - 1 - (i % sV);
          b = (cur[x] + b >= BASE);
        }
        dn_res[st] = b;
      }
      if (dn_res[0] != dn_res[1]) return false;
      vector<int> dn(sV), rv(sV);
      int b = dn_res[0];
      for (int j = sV - 1; j >= 0; j--) {
        dn[j] = b;
        rv[j] = (cur[j] + b) % BASE;
        b = (cur[j] + b >= BASE);
      }
      if (b != dn_res[0]) return false;

      V.push_back(cur); UP.push_back(up); DN.push_back(dn); EV.push_back(ev); RV.push_back(rv);

      int g = cl[step % p];
      vector<int> nxt(sV);
      for (int j = 0; j < sV; j++) nxt[j] = ev[j] + rv[md(j - g, sV)];
      cur = nxt;
      if ((step + 1) % p == 0 && cur == row0) {
        T = step + 1;
        break;
      }
    }
    if (T == 0) return false;
    clk.resize(T);
    for (int t = 0; t < T; t++) clk[t] = cl[t % p];

    // Exact twist + complement orbit representatives for jE
    // If V[t0][j] == V[0][(j+sh)%sV] or V[t0][j] == (BS-1) - V[0][(j+sh)%sV] for p | t0,
    // then jE and (jE + sh) % sV have isomorphic stationary graphs.
    vector<int> parent(sV);
    iota(parent.begin(), parent.end(), 0);
    function<int(int)> find = [&](int x) { return parent[x] == x ? x : parent[x] = find(parent[x]); };
    auto unite = [&](int x, int y) { parent[find(x)] = find(y); };
    for (int t0 = 0; t0 < T; t0 += p) {
      for (int sh = 0; sh < sV; sh++) {
        bool eq = true, comp = true;
        for (int j = 0; j < sV; j++) {
          int v0 = V[0][(j + sh) % sV];
          if (V[t0][j] != v0) eq = false;
          if (V[t0][j] != (BS - 1) - v0) comp = false;
          if (!eq && !comp) break;
        }
        if (eq || comp) {
          for (int j = 0; j < sV; j++) unite(j, (j + sh) % sV);
        }
      }
    }
    jE_reps.clear();
    for (int j = 0; j < sV; j++)
      if (find(j) == j) jE_reps.push_back(j);

    AOK_TAIL.assign(T, vector<array<int, 2>>(sV));
    EV0.assign(T, vector<array<int, 2>>(sV));
    DIN.assign(T, vector<int>(sV));
    const int LIM = 3 * sV;
    for (int t = 0; t < T; t++) {
      int g = clk[t], tn = (t + 1) % T;
      for (int jE = 0; jE < sV; jE++) {
        DIN[t][jE] = (V[t][jE] + DN[t][jE] >= BASE) ? 1 : 0;
        for (int a_top = 0; a_top < 2; a_top++) {
          int ac = a_top;
          bool ok = true;
          int ev0 = -1;
          for (int l = 0; l <= LIM; l++) {
            int col = (jE + l) % sV;
            int s = V[t][col] + ac;
            int evl = s % BASE;
            ac = (s >= BASE);
            if (l == 0) ev0 = evl;
            else if (evl + RV[t][md(jE + l - g, sV)] != V[tn][col]) ok = false;
          }
          EV0[t][jE][a_top] = ev0;
          AOK_TAIL[t][jE][a_top] = ok ? 1 : 0;
        }
      }
    }
    return true;
  }
};

struct Lay {
  u32 n = 0;
  vector<u8> cells;
  vector<u32> ht;
  u32 mask = 0;
};

static inline u64 hsh(const u8 *p, int len) {
  u64 h = 0x9E3779B97F4A7C15ULL * (u64)(len + 1);
  while (len >= 8) {
    u64 v;
    memcpy(&v, p, 8);
    h = (h ^ v) * 0x100000001B3ULL;
    h ^= h >> 29;
    p += 8;
    len -= 8;
  }
  if (len) {
    u64 v = 0;
    memcpy(&v, p, len);
    h = (h ^ v) * 0x100000001B3ULL;
    h ^= h >> 29;
  }
  h *= 0x9E3779B97F4A7C15ULL;
  return h ^ (h >> 32);
}
static void build_ht(Lay &L, int len) {
  u32 cap = 16;
  while (cap < (u64)L.n * 2 + 2) cap <<= 1;
  L.ht.assign(cap, EMPTYS);
  L.mask = cap - 1;
  for (u32 i = 0; i < L.n; i++) {
    u32 h = (u32)hsh(&L.cells[(size_t)i * len], len) & L.mask;
    while (L.ht[h] != EMPTYS) h = (h + 1) & L.mask;
    L.ht[h] = i;
  }
}
static inline long lookup(const Lay &L, const u8 *key, int len) {
  if (L.n == 0) return -1;
  u32 h = (u32)hsh(key, len) & L.mask;
  for (;;) {
    u32 v = L.ht[h];
    if (v == EMPTYS) return -1;
    if (memcmp(&L.cells[(size_t)v * len], key, len) == 0) return v;
    h = (h + 1) & L.mask;
  }
}

static void pfor(size_t n, int nth, const function<void(size_t, size_t, int)> &f) {
  if (n == 0) return;
  if (nth <= 1 || n < 2000) { f(0, n, 0); return; }
  vector<thread> th;
  size_t step = n / nth + 1;
  for (int i = 0; i < nth; i++) {
    size_t a = min(n, step * i), b = min(n, step * (i + 1));
    th.emplace_back([&, a, b, i]() { f(a, b, i); });
  }
  for (auto &x : th) x.join();
}

template <class CB>
static inline void top_succ(const BandData &B, int t, int jE, int beta, int Bud, bool allowShift,
                            const u8 *u, int K, CB &&emit) {
  const int BASE = B.BASE, g = B.clk[t], tn = (t + 1) % B.T, sV = B.sV;
  int w[64], r[64], e[64];
  for (int i = 0; i < K; i++) w[i] = u[K - 1 - i];

  int b = B.DIN[t][jE];
  for (int i = K - 1; i >= 0; i--) {
    int s = w[i] + b;
    r[i] = s % BASE;
    b = (s >= BASE);
  }
  u8 head[64], bots[32];

  for (int a_in = 0; a_in < 2; a_in++) {
    int a = a_in;
    for (int i = 0; i < K; i++) {
      int s = w[i] + a;
      e[i] = s % BASE;
      a = (s >= BASE);
    }
    const int a_top = a;
    if (!B.AOK_TAIL[t][jE][a_top]) continue;
    const int ev0 = B.EV0[t][jE][a_top];

    // STAY (etype = 2 if allowShift && beta == 0 (wait0), else 0)
    {
      int etype = (allowShift && beta == 0) ? 2 : 0;
      int ph2 = allowShift ? (((tn * sV + jE) * Bud) + (beta > 0 ? beta - 1 : 0)) : tn;
      if (g == 0) {
        if (ev0 + B.RV[t][jE] == B.V[tn][jE]) {
          for (int q = 0; q < K - 1; q++) head[q] = (u8)(e[K - 1 - q] + r[K - 1 - q]);
          bots[0] = (u8)(e[0] + r[0]);
          emit(ph2, head, bots, 1, etype);
        }
      } else {
        if (ev0 + r[K - 1] == B.V[tn][jE]) {
          for (int q = 0; q < K - 1; q++) head[q] = (u8)(e[K - 1 - q] + r[K - 2 - q]);
          for (int rin = 0; rin < BASE; rin++) bots[rin] = (u8)(e[0] + rin);
          emit(ph2, head, bots, BASE, etype);
        }
      }
    }
    // SHIFT (etype = 1)
    if (allowShift && beta == 0) {
      int ph2 = ((tn * sV + ((jE + 1) % sV)) * Bud) + (Bud - 1);
      if (g == 0) {
        if (K == 1) bots[0] = (u8)(ev0 + B.RV[t][jE]);
        else {
          head[0] = (u8)(ev0 + B.RV[t][jE]);
          for (int q = 1; q < K - 1; q++) head[q] = (u8)(e[K - q] + r[K - q]);
          bots[0] = (u8)(e[1] + r[1]);
        }
        emit(ph2, head, bots, 1, 1);
      } else {
        if (K == 1) bots[0] = (u8)(ev0 + r[K - 1]);
        else {
          head[0] = (u8)(ev0 + r[K - 1]);
          for (int q = 1; q < K - 1; q++) head[q] = (u8)(e[K - q] + r[K - 1 - q]);
          bots[0] = (u8)(e[1] + r[0]);
        }
        emit(ph2, head, bots, 1, 1);
      }
    }
  }
}

struct RunResult {
  int empty_K = 0;
  int last_K = 0;
  u64 last_states = 0;
  u64 peak_states = 0;
  bool capped = false;
  double sec = 0.0;
};

static RunResult run_closure(const BandData &B, bool allowShift, bool requireWait0, int Bud, int fixed_jE,
                             int Kmax, int nth, u64 max_cand, bool verbose) {
  auto t_all = chrono::steady_clock::now();
  const int BS = B.BS, T = B.T, sV = B.sV;
  const int NP = allowShift ? (T * sV * Bud) : T;
  vector<Lay> P(NP);
  for (auto &L : P) L.n = 1;

  RunResult res;
  for (int K = 1; K <= Kmax; K++) {
    auto t0 = chrono::steady_clock::now();
    const int Kp = K - 1;
    pfor(NP, nth, [&](size_t a, size_t b, int) {
      for (size_t l = a; l < b; l++)
        if (Kp > 0) build_ht(P[l], Kp);
    });
    vector<u64> base0(NP + 1, 0);
    for (int p = 0; p < NP; p++) base0[p + 1] = base0[p] + (u64)P[p].n * BS;
    const u64 Ncand = base0[NP];
    if (Ncand >= 0x3FFFFFF0ULL || (max_cand > 0 && Ncand > max_cand)) {
      res.capped = true;
      if (verbose)
        printf("STOPPED at K=%d: Ncand=%llu exceeds cap %llu\n", K, (unsigned long long)Ncand, (unsigned long long)max_cand);
      break;
    }

    vector<u64> off(Ncand + 1, 0);
    vector<vector<u32>> partD(nth);
    vector<vector<pair<u32, u32>>> partC(nth);
    pfor(Ncand, nth, [&](size_t aa, size_t bb, int id) {
      auto &D = partD[id];
      auto &C = partC[id];
      u8 u[64];
      int ph = (int)(upper_bound(base0.begin(), base0.end(), (u64)aa) - base0.begin()) - 1;
      for (size_t node = aa; node < bb; node++) {
        while (node >= base0[ph + 1]) ph++;
        u64 idx = node - base0[ph];
        u32 pi = (u32)(idx / BS), v = (u32)(idx % BS);
        int t, jE, beta;
        if (allowShift) {
          beta = ph % Bud;
          int rest = ph / Bud;
          t = rest / sV;
          jE = rest % sV;
        } else {
          t = ph;
          jE = fixed_jE;
          beta = 0;
        }
        if (Kp) memcpy(u, &P[ph].cells[(size_t)pi * Kp], Kp);
        u[Kp] = (u8)v;
        size_t c0 = D.size();
        top_succ(B, t, jE, beta, Bud, allowShift, u, K,
                 [&](int ph2, const u8 *head, const u8 *bots, int nb, int etype) {
                   long q = (Kp == 0) ? 0 : lookup(P[ph2], head, Kp);
                   if (q < 0 || P[ph2].n == 0) return;
                   u32 flag = (etype == 1) ? SHIFT_BIT : ((etype == 2) ? WAIT0_BIT : 0u);
                   for (int z = 0; z < nb; z++) {
                     u32 dst_node = (u32)(base0[ph2] + (u64)q * BS + bots[z]);
                     D.push_back(dst_node | flag);
                   }
                 });
        sort(D.begin() + c0, D.end());
        D.erase(unique(D.begin() + c0, D.end()), D.end());
        C.push_back({(u32)node, (u32)(D.size() - c0)});
      }
    });
    u64 M = 0;
    for (int id = 0; id < nth; id++) M += partD[id].size();
    vector<u32> dst(M);
    {
      u64 pos = 0;
      for (int id = 0; id < nth; id++) {
        if (!partD[id].empty()) memcpy(&dst[pos], partD[id].data(), partD[id].size() * sizeof(u32));
        u64 p2 = pos;
        for (auto &pr : partC[id]) {
          off[pr.first] = p2;
          p2 += pr.second;
        }
        pos += partD[id].size();
        vector<u32>().swap(partD[id]);
        vector<pair<u32, u32>>().swap(partC[id]);
      }
      off[Ncand] = pos;
    }

    const u32 UNV = 0xFFFFFFFFu;
    vector<u32> order(Ncand, UNV), low(Ncand, 0), scc_id(Ncand, 0);
    vector<u8> onst(Ncand, 0), keep(Ncand, 0);
    vector<u32> st;
    struct Fr { u32 id; u64 e; };
    vector<Fr> stk;
    u32 counter = 0, cur_scc = 0, n_sccs = 0;
    auto isacc = [&](u32 node) {
      int ph = (int)(upper_bound(base0.begin(), base0.end(), (u64)node) - base0.begin()) - 1;
      u64 idx = node - base0[ph];
      u32 pi = (u32)(idx / BS), v = (u32)(idx % BS);
      int t, jE;
      if (allowShift) {
        int rest = ph / Bud;
        t = rest / sV;
        jE = rest % sV;
      } else {
        t = ph;
        jE = fixed_jE;
      }
      int top_cell = (Kp == 0) ? (int)v : (int)P[ph].cells[(size_t)pi * Kp];
      return top_cell != B.V[t][md(jE - 1, sV)];
    };

    for (u64 root = 0; root < Ncand; root++) {
      if (order[root] != UNV) continue;
      order[root] = low[root] = counter++;
      st.push_back((u32)root);
      onst[root] = 1;
      stk.push_back({(u32)root, off[root]});
      while (!stk.empty()) {
        Fr &f = stk.back();
        if (f.e < off[(u64)f.id + 1]) {
          u32 v = dst[f.e++] & NODE_MASK;
          if (order[v] == UNV) {
            order[v] = low[v] = counter++;
            st.push_back(v);
            onst[v] = 1;
            stk.push_back({v, off[v]});
          } else if (onst[v]) {
            low[f.id] = min(low[f.id], order[v]);
          }
        } else {
          u32 id = f.id;
          stk.pop_back();
          if (!stk.empty()) {
            u32 par = stk.back().id;
            low[par] = min(low[par], low[id]);
          }
          if (low[id] == order[id]) {
            cur_scc++;
            size_t start = st.size();
            do { start--; } while (st[start] != id);
            size_t sz = st.size() - start;
            bool hasAcc = false, hasEdge = false, hasShift = false, hasWait0 = false;
            for (size_t i = start; i < st.size(); i++) {
              u32 u = st[i];
              onst[u] = 0;
              scc_id[u] = cur_scc;
              if (!hasAcc && isacc(u)) hasAcc = true;
            }
            if (hasAcc) {
              if (sz >= 2) hasEdge = true;
              for (size_t i = start; i < st.size(); i++) {
                u32 u = st[i];
                for (u64 e = off[u]; e < off[(u64)u + 1]; e++) {
                  if (scc_id[dst[e] & NODE_MASK] == cur_scc) {
                    hasEdge = true;
                    if (dst[e] & SHIFT_BIT) hasShift = true;
                    if (dst[e] & WAIT0_BIT) hasWait0 = true;
                  }
                }
                if (hasEdge && (!allowShift || (hasShift && (!requireWait0 || hasWait0)))) break;
              }
            }
            bool ok_scc = allowShift ? (hasAcc && hasShift && (!requireWait0 || hasWait0)) : (hasAcc && hasEdge);
            if (ok_scc) {
              n_sccs++;
              for (size_t i = start; i < st.size(); i++) keep[st[i]] = 1;
            }
            st.resize(start);
          }
        }
      }
    }
    vector<Lay> New(NP);
    u64 total = 0, nacc = 0;
    for (int ph = 0; ph < NP; ph++) {
      Lay &L = New[ph];
      for (u64 node = base0[ph]; node < base0[ph + 1]; node++)
        if (keep[node]) {
          u64 idx = node - base0[ph];
          u32 pi = (u32)(idx / BS), v = (u32)(idx % BS);
          if (Kp) L.cells.insert(L.cells.end(), P[ph].cells.begin() + (size_t)pi * Kp, P[ph].cells.begin() + (size_t)(pi + 1) * Kp);
          L.cells.push_back((u8)v);
          L.n++;
          total++;
          if (isacc((u32)node)) nacc++;
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    res.last_K = K;
    res.last_states = total;
    res.peak_states = max(res.peak_states, total);
    if (verbose) {
      printf("K %2d states %10llu acc %9llu sccs %4u cand %10llu edges %10llu time %.2fs\n",
             K, (unsigned long long)total, (unsigned long long)nacc, n_sccs,
             (unsigned long long)Ncand, (unsigned long long)M, sec);
      fflush(stdout);
    }
    P = std::move(New);
    if (total == 0) {
      res.empty_K = K;
      if (verbose) printf("EMPTY at K=%d\n", K);
      break;
    }
  }
  res.sec = chrono::duration<double>(chrono::steady_clock::now() - t_all).count();
  return res;
}

static vector<int> parse_csv(const string &s) {
  vector<int> out;
  stringstream ss(s);
  string tok;
  while (getline(ss, tok, ','))
    if (!tok.empty()) out.push_back(stoi(tok));
  return out;
}

static void run_one_band(int base, const string &clk_str, const vector<int> &row0,
                         const string &mode, int Bud, int Kmax, int nth, u64 max_cand, bool verbose) {
  BandData B;
  if (!B.init(base, clk_str, row0)) {
    printf("INVALID_BAND\n");
    return;
  }
  string rstr;
  for (size_t i = 0; i < row0.size(); i++) rstr += to_string(row0[i]) + (i + 1 < row0.size() ? "," : "");

  if (mode == "stat") {
    int maxK0 = 0;
    bool all_dead = true;
    double tot_sec = 0;
    string detail;
    for (size_t ri = 0; ri < B.jE_reps.size(); ri++) {
      int jE = B.jE_reps[ri];
      if (verbose) printf("--- stat band=[%s] T=%d jE=%d (rep %zu/%zu) ---\n", rstr.c_str(), B.T, jE, ri+1, B.jE_reps.size());
      auto r = run_closure(B, false, false, 1, jE, Kmax, nth, max_cand, verbose);
      tot_sec += r.sec;
      if (r.empty_K > 0) {
        maxK0 = max(maxK0, r.empty_K);
        detail += "j" + to_string(jE) + ":" + to_string(r.empty_K) + (ri + 1 < B.jE_reps.size() ? "/" : "");
      } else {
        all_dead = false;
        detail += "j" + to_string(jE) + ":" + (r.capped ? "CAP@" : "LIVE@") + to_string(r.last_K) +
                  "(" + to_string(r.last_states) + ",pk=" + to_string(r.peak_states) + ")" +
                  (ri + 1 < B.jE_reps.size() ? "/" : "");
      }
    }
    printf("STAT  band=[%s] s=%d T=%3d reps=%zu | %s maxK0=%2d detail=[%s] (%.2fs)\n",
           rstr.c_str(), B.sV, B.T, B.jE_reps.size(),
           all_dead ? "ALL_DEAD" : "ALIVE   ", maxK0, detail.c_str(), tot_sec);
    fflush(stdout);
  } else {
    bool reqW0 = (mode == "strict_shift");
    if (verbose) printf("--- %s band=[%s] T=%d Bud=%d ---\n", mode.c_str(), rstr.c_str(), B.T, Bud);
    auto r = run_closure(B, true, reqW0, Bud, 0, Kmax, nth, max_cand, verbose);
    printf("%s band=[%s] s=%d T=%3d Bud=%d | %s K=%2d states=%llu pk=%llu (%.2fs)\n",
           reqW0 ? "SSHFT" : "SHIFT",
           rstr.c_str(), B.sV, B.T, Bud,
           r.empty_K > 0 ? "DEAD    " : (r.capped ? "CAPPED  " : "ALIVE   "),
           r.empty_K > 0 ? r.empty_K : r.last_K,
           (unsigned long long)r.last_states, (unsigned long long)r.peak_states, r.sec);
    fflush(stdout);
  }
}

int main(int argc, char **argv) {
  if (argc < 8) die("usage: top_band_mc2 BASE CLKSTR ROW_CSV MODE BUD KMAX THREADS [MAXCAND] | batch ...");
  if (string(argv[1]) == "batch") {
    if (argc < 9) die("usage: top_band_mc2 batch BASE CLKSTR BANDFILE MODE BUD KMAX THREADS [MAXCAND]");
    int base = atoi(argv[2]);
    string clk_str = argv[3];
    FILE *f = fopen(argv[4], "r");
    if (!f) die("open bandfile");
    string mode = argv[5];
    int Bud = atoi(argv[6]);
    int Kmax = atoi(argv[7]);
    int nth = atoi(argv[8]);
    u64 max_cand = (argc > 9) ? strtoull(argv[9], 0, 10) : 20000000ULL;
    char buf[1024];
    while (fgets(buf, sizeof(buf), f)) {
      string line(buf);
      while (!line.empty() && (line.back() == '\n' || line.back() == '\r' || line.back() == ' ')) line.pop_back();
      if (line.empty() || line[0] == '#') continue;
      auto row0 = parse_csv(line);
      run_one_band(base, clk_str, row0, mode, Bud, Kmax, nth, max_cand, false);
    }
    fclose(f);
  } else {
    int base = atoi(argv[1]);
    string clk_str = argv[2];
    auto row0 = parse_csv(argv[3]);
    string mode = argv[4];
    int Bud = atoi(argv[5]);
    int Kmax = atoi(argv[6]);
    int nth = atoi(argv[7]);
    u64 max_cand = (argc > 8) ? strtoull(argv[8], 0, 10) : 40000000ULL;
    run_one_band(base, clk_str, row0, mode, Bud, Kmax, nth, max_cand, true);
  }
  return 0;
}

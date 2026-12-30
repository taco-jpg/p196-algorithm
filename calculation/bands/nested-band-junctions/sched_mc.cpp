// sched_mc.cpp -- Deterministic-schedule fixed-(N, delta) exact relaxation (BOTH bottom-anchored
// above outer lattice W AND top-anchored below inner band V) using the balanced envelope schedule
//   s0(t) = floor(delta * t / N),  ds(t) = s0(t+1) - s0(t) in {0, 1}.
//
// Soundness (Envelope Lemma, PAPER PROOF):
//   For ANY (N, delta) periodic moving seam (ANY junction width |J|, ANY bursty front trajectory,
//   ANY partner band != this band):
//   - Bottom-anchored (bot): let c_t = first col deviating from W. Then c_{t+N} = c_t + delta,
//     so f(t) = s0(t) + min_{0<=u<N}(c_u - s0(u)) satisfies f(t) <= c_t, f(t*) = c_{t*} (accepting),
//     and f(t+1) - f(t) = ds(t). Thus [f(t), f(t)+K) traces an accepting closed walk of length N
//     in the N-layered graph for some j0 in 0..sW-1 and tau in 0..T_rot-1 (step p).
//   - Top-anchored (top): let d_t = last col deviating from V. Then d_{t+N} = d_t + delta,
//     so g(t) = s0(t) + max_{0<=u<N}(d_u - s0(u)) + 1 satisfies g(t) > d_t, g(t*)-1 = d_{t*} (accepting),
//     and g(t+1) - g(t) = ds(t). Thus [g(t)-K, g(t)) traces an accepting closed walk of length N.
//
// Supports:
//   - All-period SCC pruning in the N-layered graph (Cyc_sched_acc(K)): every cycle has length a multiple of N!
//   - Optional exact-length-N pruning (E_sched_acc(K, N)) when Ncand is small enough (exact N-step bitset/reachability).
//
// Usage:
//   sched_mc bot BASE CLKSTR ROW_CSV N DELTA KMAX THREADS [MAXCAND] [TAU]
//   sched_mc top BASE CLKSTR ROW_CSV N DELTA KMAX THREADS [MAXCAND] [TAU]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

static const u32 EMPTYS = 0xFFFFFFFFu;
static void die(const char *s) { fprintf(stderr, "FATAL %s\n", s); exit(3); }
static inline int md(int a, int b) { return ((a % b) + b) % b; }

struct BandSched {
  int BASE = 10, BS = 19, p = 0, s = 0, N = 0, delta = 0;
  vector<int> clk; // length N
  vector<vector<int>> W, UP, DN, EV, RV; // indexed by t in 0..N-1 (W[N] verified == shift^{-delta} W[0])
  vector<vector<array<int, 2>>> BOK, RB1;     // for bot
  vector<vector<array<int, 2>>> AOK, EV0;     // for top
  vector<vector<int>> DIN;                    // for top
  vector<vector<vector<int>>> TOPS0;          // for bot shift at g=0
  vector<int> s0, ds;                         // length N+1 / N

  bool init(int base_, const string &clk_str, const vector<int> &row_orig, int tau, int N_, int delta_) {
    BASE = base_; BS = 2 * BASE - 1;
    p = (int)clk_str.size(); s = (int)row_orig.size();
    N = N_; delta = delta_;
    vector<int> cl(p);
    for (int i = 0; i < p; i++) cl[i] = clk_str[i] - '0';

    auto step_row = [&](const vector<int> &cur, int g, vector<int> &up, vector<int> &dn,
                        vector<int> &ev, vector<int> &rv, vector<int> &nxt) -> bool {
      int ur[2], dr[2];
      for (int st = 0; st < 2; st++) {
        int a = st;
        for (int i = 0; i < 4 * s; i++) a = (cur[i % s] + a >= BASE);
        ur[st] = a;
      }
      if (ur[0] != ur[1]) return false;
      up.resize(s); ev.resize(s);
      int a = ur[0];
      for (int j = 0; j < s; j++) { up[j] = a; ev[j] = (cur[j] + a) % BASE; a = (cur[j] + a >= BASE); }
      if (a != ur[0]) return false;

      for (int st = 0; st < 2; st++) {
        int b = st;
        for (int i = 0; i < 4 * s; i++) { int x = s - 1 - (i % s); b = (cur[x] + b >= BASE); }
        dr[st] = b;
      }
      if (dr[0] != dr[1]) return false;
      dn.resize(s); rv.resize(s);
      int b = dr[0];
      for (int j = s - 1; j >= 0; j--) { dn[j] = b; rv[j] = (cur[j] + b) % BASE; b = (cur[j] + b >= BASE); }
      if (b != dr[0]) return false;

      nxt.resize(s);
      for (int j = 0; j < s; j++) nxt[j] = ev[j] + rv[md(j - g, s)];
      return true;
    };

    vector<int> cur = row_orig;
    for (int t = 0; t < tau; t++) {
      vector<int> u, d, e, r, nx;
      if (!step_row(cur, cl[t % p], u, d, e, r, nx)) return false;
      cur = nx;
    }
    vector<int> row0 = cur;
    clk.resize(N);
    W.resize(N + 1); UP.resize(N); DN.resize(N); EV.resize(N); RV.resize(N);
    for (int t = 0; t < N; t++) {
      clk[t] = cl[(tau + t) % p];
      W[t] = cur;
      vector<int> nx;
      if (!step_row(cur, clk[t], UP[t], DN[t], EV[t], RV[t], nx)) return false;
      cur = nx;
    }
    W[N] = cur;
    // Verify compatibility: W[N][(j + delta) % s] == W[0][j] for all j!
    for (int j = 0; j < s; j++) {
      if (W[N][md(j + delta, s)] != W[0][j]) return false;
    }

    s0.resize(N + 1); ds.resize(N);
    for (int t = 0; t <= N; t++) s0[t] = (int)((1LL * delta * t) / N);
    for (int t = 0; t < N; t++) ds[t] = s0[t + 1] - s0[t];

    const int LIM = 3 * s;
    BOK.assign(N, vector<array<int, 2>>(s));
    RB1 = BOK;
    AOK.assign(N, vector<array<int, 2>>(s));
    EV0 = AOK;
    DIN.assign(N, vector<int>(s));
    for (int t = 0; t < N; t++) {
      int g = clk[t];
      for (int j = 0; j < s; j++) {
        // Bottom BOK / RB1
        for (int bb = 0; bb < 2; bb++) {
          vector<int> rr(LIM + 3);
          int b = bb;
          for (int l = 1; l <= LIM + 2; l++) {
            int col = md(j - l, s);
            int sv = W[t][col] + b;
            rr[l] = sv % BASE;
            b = (sv >= BASE);
          }
          bool ok = true;
          for (int l = 1; l <= LIM; l++) {
            int coly = md(j - l, s);
            if (EV[t][coly] + rr[g ? l + 1 : l] != W[t + 1][coly]) ok = false;
          }
          BOK[t][j][bb] = ok ? 1 : 0;
          RB1[t][j][bb] = rr[1];
        }
        // Top DIN / AOK / EV0
        DIN[t][j] = (W[t][j] + DN[t][j] >= BASE) ? 1 : 0;
        for (int a_top = 0; a_top < 2; a_top++) {
          int ac = a_top; bool ok = true; int ev0 = -1;
          for (int l = 0; l <= LIM; l++) {
            int col = (j + l) % s;
            int sv = W[t][col] + ac;
            int evl = sv % BASE;
            ac = (sv >= BASE);
            if (l == 0) ev0 = evl;
            else if (evl + RV[t][md(j + l - g, s)] != W[t + 1][col]) ok = false;
          }
          EV0[t][j][a_top] = ev0;
          AOK[t][j][a_top] = ok ? 1 : 0;
        }
      }
    }
    TOPS0.assign(2, vector<vector<int>>(2));
    for (int a = 0; a < 2; a++)
      for (int Din = 0; Din < 2; Din++) {
        vector<char> seen(BS + 2, 0);
        for (int pv = 0; pv < BS; pv++)
          for (int bp = 0; bp < 2; bp++) {
            if ((int)(pv + bp >= BASE) != Din) continue;
            seen[(pv + a) % BASE + (pv + bp) % BASE] = 1;
          }
        for (int v = 0; v < (int)seen.size(); v++)
          if (seen[v]) TOPS0[a][Din].push_back(v);
      }
    return true;
  }
};

struct Lay { u32 n = 0; vector<u8> cells; vector<u32> ht; u32 mask = 0; };
static inline u64 hsh(const u8 *p, int len) {
  u64 h = 0x9E3779B97F4A7C15ULL * (u64)(len + 1);
  while (len >= 8) { u64 v; memcpy(&v, p, 8); h = (h ^ v) * 0x100000001B3ULL; h ^= h >> 29; p += 8; len -= 8; }
  if (len) { u64 v = 0; memcpy(&v, p, len); h = (h ^ v) * 0x100000001B3ULL; h ^= h >> 29; }
  h *= 0x9E3779B97F4A7C15ULL;
  return h ^ (h >> 32);
}
static void build_ht(Lay &L, int len) {
  u32 cap = 16; while (cap < (u64)L.n * 2 + 2) cap <<= 1;
  L.ht.assign(cap, EMPTYS); L.mask = cap - 1;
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
    u32 v = L.ht[h]; if (v == EMPTYS) return -1;
    if (memcmp(&L.cells[(size_t)v * len], key, len) == 0) return v;
    h = (h + 1) & L.mask;
  }
}
static void pfor(size_t n, int nth, const function<void(size_t, size_t, int)> &f) {
  if (n == 0) return;
  if (nth <= 1 || n < 2000) { f(0, n, 0); return; }
  vector<thread> th; size_t step = n / nth + 1;
  for (int i = 0; i < nth; i++) {
    size_t a = min(n, step * i), b = min(n, step * (i + 1));
    th.emplace_back([&, a, b, i]() { f(a, b, i); });
  }
  for (auto &x : th) x.join();
}

template <class CB>
static inline void bot_step(const BandSched &B, int t, int j, int sh, const u8 *w, int K, CB &&emit) {
  const int BASE = B.BASE, g = B.clk[t];
  int e[64], r[64], a = B.UP[t][j];
  for (int i = 0; i < K; i++) { int sv = w[i] + a; e[i] = sv % BASE; a = (sv >= BASE); }
  u8 nw[64], tops[64];
  for (int Din = 0; Din < 2; Din++) {
    int b = Din;
    for (int i = K - 1; i >= 0; i--) { int sv = w[i] + b; r[i] = sv % BASE; b = (sv >= BASE); }
    if (!B.BOK[t][j][b]) continue;
    const int rb1 = B.RB1[t][j][b];
    if (sh == 0) {
      if (g == 0) {
        for (int i = 0; i < K - 1; i++) nw[i] = (u8)(e[i] + r[i]);
        tops[0] = (u8)(e[K - 1] + r[K - 1]);
      } else {
        int prev = rb1;
        for (int i = 0; i < K; i++) {
          int val = e[i] + prev; prev = r[i];
          if (i < K - 1) nw[i] = (u8)val; else tops[0] = (u8)val;
        }
      }
      emit(nw, tops, 1);
    } else {
      int leave = e[0] + (g == 1 ? rb1 : r[0]);
      if (leave != B.W[t + 1][j]) continue;
      if (g == 1) {
        for (int i = 0; i < K - 1; i++) nw[i] = (u8)(e[i + 1] + r[i]);
        for (int v = 0; v < BASE; v++) tops[v] = (u8)(v + r[K - 1]);
        emit(nw, tops, BASE);
      } else {
        for (int i = 0; i < K - 1; i++) nw[i] = (u8)(e[i + 1] + r[i + 1]);
        const auto &tv = B.TOPS0[a][Din];
        for (size_t z = 0; z < tv.size(); z++) tops[z] = (u8)tv[z];
        emit(nw, tops, (int)tv.size());
      }
    }
  }
}

template <class CB>
static inline void top_step(const BandSched &B, int t, int j, int sh, const u8 *u, int K, CB &&emit) {
  const int BASE = B.BASE, g = B.clk[t];
  int w[64], r[64], e[64];
  for (int i = 0; i < K; i++) w[i] = u[K - 1 - i];
  int b = B.DIN[t][j];
  for (int i = K - 1; i >= 0; i--) { int sv = w[i] + b; r[i] = sv % BASE; b = (sv >= BASE); }
  u8 head[64], bots[32];
  for (int a_in = 0; a_in < 2; a_in++) {
    int a = a_in;
    for (int i = 0; i < K; i++) { int sv = w[i] + a; e[i] = sv % BASE; a = (sv >= BASE); }
    if (!B.AOK[t][j][a]) continue;
    const int ev0 = B.EV0[t][j][a];
    if (sh == 0) {
      if (g == 0) {
        if (ev0 + B.RV[t][j] != B.W[t + 1][j]) continue;
        for (int q = 0; q < K - 1; q++) head[q] = (u8)(e[K - 1 - q] + r[K - 1 - q]);
        bots[0] = (u8)(e[0] + r[0]);
        emit(head, bots, 1);
      } else {
        if (ev0 + r[K - 1] != B.W[t + 1][j]) continue;
        for (int q = 0; q < K - 1; q++) head[q] = (u8)(e[K - 1 - q] + r[K - 2 - q]);
        for (int rin = 0; rin < BASE; rin++) bots[rin] = (u8)(e[0] + rin);
        emit(head, bots, BASE);
      }
    } else {
      if (g == 0) {
        if (K == 1) bots[0] = (u8)(ev0 + B.RV[t][j]);
        else {
          head[0] = (u8)(ev0 + B.RV[t][j]);
          for (int q = 1; q < K - 1; q++) head[q] = (u8)(e[K - q] + r[K - q]);
          bots[0] = (u8)(e[1] + r[1]);
        }
        emit(head, bots, 1);
      } else {
        if (K == 1) bots[0] = (u8)(ev0 + r[K - 1]);
        else {
          head[0] = (u8)(ev0 + r[K - 1]);
          for (int q = 1; q < K - 1; q++) head[q] = (u8)(e[K - q] + r[K - 1 - q]);
          bots[0] = (u8)(e[1] + r[0]);
        }
        emit(head, bots, 1);
      }
    }
  }
}

static int run_one_j0(const BandSched &B, bool isTop, int j0, int Kmax, int nth, u64 max_cand, bool verbose) {
  const int BS = B.BS, N = B.N, s = B.s;
  vector<Lay> P(N);
  for (auto &L : P) L.n = 1;
  for (int K = 1; K <= Kmax; K++) {
    auto t0 = chrono::steady_clock::now();
    const int Kp = K - 1;
    pfor(N, nth, [&](size_t a, size_t b, int) {
      for (size_t l = a; l < b; l++) if (Kp > 0) build_ht(P[l], Kp);
    });
    vector<u64> base0(N + 1, 0);
    for (int t = 0; t < N; t++) base0[t + 1] = base0[t] + (u64)P[t].n * BS;
    const u64 Ncand = base0[N];
    if (Ncand >= 0x7FFFFFF0ULL || (max_cand > 0 && Ncand > max_cand)) {
      if (verbose) printf("  j0=%2d STOPPED at K=%d Ncand=%llu\n", j0, K, (unsigned long long)Ncand);
      return 0;
    }
    vector<u64> off(Ncand + 1, 0);
    vector<vector<u32>> partD(nth);
    vector<vector<pair<u32, u32>>> partC(nth);
    pfor(Ncand, nth, [&](size_t aa, size_t bb, int id) {
      auto &D = partD[id]; auto &C = partC[id]; u8 buf[64];
      int t = (int)(upper_bound(base0.begin(), base0.end(), (u64)aa) - base0.begin()) - 1;
      for (size_t node = aa; node < bb; node++) {
        while (node >= base0[t + 1]) t++;
        u64 idx = node - base0[t];
        u32 pi = (u32)(idx / BS), v = (u32)(idx % BS);
        int j = (j0 + B.s0[t]) % s, sh = B.ds[t], tn = (t + 1) % N;
        if (Kp) memcpy(buf, &P[t].cells[(size_t)pi * Kp], Kp);
        buf[Kp] = (u8)v;
        size_t c0 = D.size();
        auto cb = [&](const u8 *head, const u8 *ext, int ne) {
          long q = (Kp == 0) ? 0 : lookup(P[tn], head, Kp);
          if (q < 0 || P[tn].n == 0) return;
          for (int z = 0; z < ne; z++) D.push_back((u32)(base0[tn] + (u64)q * BS + ext[z]));
        };
        if (isTop) top_step(B, t, j, sh, buf, K, cb);
        else bot_step(B, t, j, sh, buf, K, cb);
        sort(D.begin() + c0, D.end());
        D.erase(unique(D.begin() + c0, D.end()), D.end());
        C.push_back({(u32)node, (u32)(D.size() - c0)});
      }
    });
    u64 M = 0; for (int id = 0; id < nth; id++) M += partD[id].size();
    vector<u32> dst(M);
    {
      u64 pos = 0;
      for (int id = 0; id < nth; id++) {
        if (!partD[id].empty()) memcpy(&dst[pos], partD[id].data(), partD[id].size() * sizeof(u32));
        u64 p2 = pos;
        for (auto &pr : partC[id]) { off[pr.first] = p2; p2 += pr.second; }
        pos += partD[id].size();
        vector<u32>().swap(partD[id]); vector<pair<u32, u32>>().swap(partC[id]);
      }
      off[Ncand] = pos;
    }

    const u32 UNV = 0xFFFFFFFFu;
    vector<u32> order(Ncand, UNV), low(Ncand, 0);
    vector<u8> onst(Ncand, 0), keep(Ncand, 0);
    vector<u32> st;
    struct Fr { u32 id; u64 e; };
    vector<Fr> stk;
    u32 counter = 0;
    auto isacc = [&](u32 node) {
      int t = (int)(upper_bound(base0.begin(), base0.end(), (u64)node) - base0.begin()) - 1;
      u64 idx = node - base0[t];
      u32 pi = (u32)(idx / BS), v = (u32)(idx % BS);
      int j = (j0 + B.s0[t]) % s;
      int cell0 = (Kp == 0) ? (int)v : (int)P[t].cells[(size_t)pi * Kp];
      int ref = isTop ? B.W[t][md(j - 1, s)] : B.W[t][j];
      return cell0 != ref;
    };
    for (u64 root = 0; root < Ncand; root++) {
      if (order[root] != UNV) continue;
      order[root] = low[root] = counter++; st.push_back((u32)root); onst[root] = 1;
      stk.push_back({(u32)root, off[root]});
      while (!stk.empty()) {
        Fr &f = stk.back();
        if (f.e < off[(u64)f.id + 1]) {
          u32 v = dst[f.e++];
          if (order[v] == UNV) {
            order[v] = low[v] = counter++; st.push_back(v); onst[v] = 1; stk.push_back({v, off[v]});
          } else if (onst[v]) low[f.id] = min(low[f.id], order[v]);
        } else {
          u32 id = f.id; stk.pop_back();
          if (!stk.empty()) low[stk.back().id] = min(low[stk.back().id], low[id]);
          if (low[id] == order[id]) {
            size_t start = st.size(); do { start--; } while (st[start] != id);
            size_t sz = st.size() - start;
            bool hasAcc = false;
            for (size_t i = start; i < st.size(); i++) {
              u32 u = st[i]; onst[u] = 0;
              if (!hasAcc && isacc(u)) hasAcc = true;
            }
            if (hasAcc && sz >= 2) {
              for (size_t i = start; i < st.size(); i++) keep[st[i]] = 1;
            }
            st.resize(start);
          }
        }
      }
    }
    vector<Lay> New(N); u64 total = 0, nacc = 0;
    for (int t = 0; t < N; t++) {
      Lay &L = New[t];
      for (u64 node = base0[t]; node < base0[t + 1]; node++)
        if (keep[node]) {
          u64 idx = node - base0[t]; u32 pi = (u32)(idx / BS), v = (u32)(idx % BS);
          if (Kp) L.cells.insert(L.cells.end(), P[t].cells.begin() + (size_t)pi * Kp, P[t].cells.begin() + (size_t)(pi + 1) * Kp);
          L.cells.push_back((u8)v); L.n++; total++;
          if (isacc((u32)node)) nacc++;
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (verbose) {
      printf("  j0=%2d K=%2d states=%10llu acc=%9llu cand=%10llu time=%.2fs\n",
             j0, K, (unsigned long long)total, (unsigned long long)nacc, (unsigned long long)Ncand, sec);
      fflush(stdout);
    }
    P = std::move(New);
    if (total == 0) return K;
  }
  return 0;
}

static vector<int> parse_csv(const string &s) {
  vector<int> out; stringstream ss(s); string tok;
  while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
  return out;
}

int main(int argc, char **argv) {
  if (argc < 9) die("usage: sched_mc bot|top BASE CLKSTR ROW_CSV N DELTA KMAX THREADS [MAXCAND] [TAU]");
  bool isTop = (string(argv[1]) == "top");
  int base = atoi(argv[2]); string clk = argv[3];
  auto row = parse_csv(argv[4]);
  int N = atoi(argv[5]), delta = atoi(argv[6]), Kmax = atoi(argv[7]), nth = atoi(argv[8]);
  u64 max_cand = (argc > 9) ? strtoull(argv[9], 0, 10) : 25000000ULL;
  int tau = (argc > 10) ? atoi(argv[10]) : 0;

  BandSched B;
  if (!B.init(base, clk, row, tau, N, delta)) {
    printf("INCOMPATIBLE %s N=%d delta=%d tau=%d\n", argv[1], N, delta, tau);
    return 0;
  }
  printf("# sched_mc %s base=%d clk=%s s=%d N=%d delta=%d tau=%d\n", argv[1], base, clk.c_str(), B.s, N, delta, tau);
  int dead = 0, maxK0 = 0;
  for (int j0 = 0; j0 < B.s; j0++) {
    int k0 = run_one_j0(B, isTop, j0, Kmax, nth, max_cand, true);
    if (k0 > 0) { dead++; maxK0 = max(maxK0, k0); printf("  => j0=%2d DEAD at K=%d\n", j0, k0); }
    else printf("  => j0=%2d ALIVE/CAPPED\n", j0);
    fflush(stdout);
  }
  printf("SUMMARY %s N=%d delta=%d tau=%d | dead=%d/%d maxK0=%d\n", argv[1], N, delta, tau, dead, B.s, maxK0);
  return 0;
}

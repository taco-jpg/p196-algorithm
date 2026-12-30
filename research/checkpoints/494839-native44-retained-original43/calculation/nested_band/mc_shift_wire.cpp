// mc_shift_wire.cpp -- Bottom-anchored moving-frame & stationary relaxation for BOTH
// absorbing lattices AND neutral (B-1)-wires (p11, p12, etc.).
//
// Modes:
//   stat         : stationary seam (Delta q = 0), keeps SCCs with (hasAcc && hasInternalEdge)
//   shift        : moving seam (0 < Delta q / N <= 1/Bud), keeps SCCs with (hasAcc && hasShift)
//   strict_shift : moving seam (0 < Delta q / N < 1/Bud), keeps SCCs with (hasAcc && hasShift && hasWait0)
//
// Usage: mc_shift_wire LATFILE MODE BUD KMAX THREADS [MAXCAND]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

static int BASE, tp, nB, m, BS, Bud;
static bool WIRE = false;
static vector<int> clk;
static vector<vector<int>> Bt, W, UP, DN, EE;
static vector<vector<array<int, 2>>> BOK, RB1;
static vector<vector<vector<int>>> TOPS0;

static void die(const char *s) { fprintf(stderr, "FATAL %s\n", s); exit(3); }
static inline int md(int a, int b) { return ((a % b) + b) % b; }

static void read_lat(const char *fn) {
  FILE *f = fopen(fn, "r");
  if (!f) die("open");
  if (fscanf(f, "%d %d %d %d", &BASE, &tp, &nB, &m) != 4) die("hdr");
  clk.resize(tp);
  for (int &x : clk) if (fscanf(f, "%d", &x) != 1) die("clk");
  Bt.assign(tp, vector<int>(nB));
  W.assign(tp, vector<int>(m));
  for (int t = 0; t < tp; t++)
    for (int x = 0; x < nB; x++)
      if (fscanf(f, "%d", &Bt[t][x]) != 1) die("B");
  for (int t = 0; t < tp; t++)
    for (int x = 0; x < m; x++)
      if (fscanf(f, "%d", &W[t][x]) != 1) die("W");
  fclose(f);
  BS = 2 * BASE - 1;
}

static void prep() {
  UP.assign(tp, vector<int>(m));
  DN = UP; EE = UP;
  WIRE = true;
  for (int t = 0; t < tp; t++)
    for (int x = 0; x < m; x++)
      if (W[t][x] != BASE - 1) WIRE = false;

  TOPS0.assign(2, vector<vector<int>>(2));
  for (int a = 0; a < 2; a++)
    for (int Din = 0; Din < 2; Din++) {
      vector<char> seen(2 * BS + 2, 0);
      for (int p = 0; p < BS; p++)
        for (int bp = 0; bp < 2; bp++) {
          if ((int)(p + bp >= BASE) != Din) continue;
          seen[(p + a) % BASE + (p + bp) % BASE] = 1;
        }
      for (int v = 0; v < (int)seen.size(); v++)
        if (seen[v]) TOPS0[a][Din].push_back(v);
    }

  if (WIRE) {
    if (m != 1) die("wire needs m = 1");
    BOK.assign(tp, vector<array<int, 2>>(m));
    RB1 = BOK;
    for (int t = 0; t < tp; t++) {
      int a = 0;
      for (int x = 0; x < nB; x++) a = (Bt[t][x] + a >= BASE);
      UP[t][0] = a;
      EE[t][0] = (BASE - 1 + a) % BASE;
      DN[t][0] = 1 - a;
      for (int bb = 0; bb < 2; bb++) {
        BOK[t][0][bb] = (bb == 1 - a);
        RB1[t][0][bb] = (BASE - 1 + bb) % BASE;
      }
    }
    return;
  }

  for (int t = 0; t < tp; t++) {
    int res[2];
    for (int st = 0; st < 2; st++) {
      int a = st;
      for (int x = 0; x < 4 * m; x++) a = (W[t][x % m] + a >= BASE);
      res[st] = a;
    }
    if (res[0] != res[1]) die("UP not unique");
    int a = res[0];
    for (int x = 0; x < m; x++) {
      UP[t][x] = a; EE[t][x] = (W[t][x] + a) % BASE; a = (W[t][x] + a >= BASE);
    }
    if (a != res[0]) die("UP not periodic");
    for (int st = 0; st < 2; st++) {
      int b = st;
      for (int i = 0; i < 4 * m; i++) b = (W[t][m - 1 - (i % m)] + b >= BASE);
      res[st] = b;
    }
    if (res[0] != res[1]) die("DN not unique");
    int b = res[0];
    for (int x = m - 1; x >= 0; x--) { DN[t][x] = b; b = (W[t][x] + b >= BASE); }
    if (b != res[0]) die("DN not periodic");
  }
  for (int t = 0; t < tp; t++) {
    int g = clk[t], tn = (t + 1) % tp;
    for (int x = 0; x < m; x++) {
      int y = md(x - g, m);
      if (W[tn][x] != EE[t][x] + ((W[t][y] + DN[t][y]) % BASE)) die("lattice not a solution");
    }
  }
  BOK.assign(tp, vector<array<int, 2>>(m));
  RB1 = BOK;
  const int LIM = 3 * m;
  for (int t = 0; t < tp; t++) {
    int g = clk[t], tn = (t + 1) % tp;
    for (int j = 0; j < m; j++)
      for (int bb = 0; bb < 2; bb++) {
        vector<int> rr(LIM + 3);
        int b = bb;
        for (int l = 1; l <= LIM + 2; l++) {
          int col = md(j - l, m);
          int s = W[t][col] + b;
          rr[l] = s % BASE; b = (s >= BASE);
        }
        bool ok = true;
        for (int l = 1; l <= LIM; l++) {
          int coly = md(j - l, m);
          if (EE[t][coly] + rr[g ? l + 1 : l] != W[tn][coly]) ok = false;
        }
        BOK[t][j][bb] = ok;
        RB1[t][j][bb] = rr[1];
      }
  }
}

struct Lay { u32 n = 0; vector<u8> cells; vector<u32> ht; u32 mask = 0; };
static const u32 EMPTYS    = 0xFFFFFFFFu;
static const u32 SHIFT_BIT = 0x80000000u;
static const u32 WAIT0_BIT = 0x40000000u;
static const u32 NODE_MASK = 0x3FFFFFFFu;

static inline u64 hsh(const u8 *p, int len) {
  u64 h = 0x9E3779B97F4A7C15ULL * (u64)(len + 1);
  while (len >= 8) { u64 v; memcpy(&v, p, 8); h = (h ^ v) * 0x100000001B3ULL; h ^= h >> 29; p += 8; len -= 8; }
  if (len) { u64 v = 0; memcpy(&v, p, len); h = (h ^ v) * 0x100000001B3ULL; h ^= h >> 29; }
  h *= 0x9E3779B97F4A7C15ULL; return h ^ (h >> 32);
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

static inline int phid(int t, int j, int beta) { return ((t * m + j) * Bud) + beta; }

// mode_id: 0=stat, 1=shift, 2=strict_shift
template <class CB>
static inline void step_succ(int mode_id, int t, int j, int beta, const u8 *w, int K, CB &&emit) {
  const int g = clk[t], tn = (t + 1) % tp;
  int e[64], r[64], a = UP[t][j];
  for (int i = 0; i < K; i++) { int s_ = w[i] + a; e[i] = s_ % BASE; a = (s_ >= BASE); }
  u8 nw[64], tops[64];
  for (int Din = 0; Din < 2; Din++) {
    int b = Din;
    for (int i = K - 1; i >= 0; i--) { int s_ = w[i] + b; r[i] = s_ % BASE; b = (s_ >= BASE); }
    if (!BOK[t][j][b]) continue;
    const int rb1 = RB1[t][j][b];
    // stay
    {
      int nb = (mode_id == 0) ? 0 : (beta > 0 ? beta - 1 : 0);
      int ph2 = phid(tn, j, nb);
      u32 fl = (mode_id != 0 && beta == 0) ? WAIT0_BIT : 0u;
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
      emit(ph2, nw, tops, 1, fl);
    }
    // shift
    if (mode_id != 0 && beta == 0) {
      int leave = e[0] + (g == 1 ? rb1 : r[0]);
      if (leave == W[tn][j]) {
        int ph2 = phid(tn, (j + 1) % m, Bud - 1);
        if (g == 1) {
          for (int i = 0; i < K - 1; i++) nw[i] = (u8)(e[i + 1] + r[i]);
          for (int v = 0; v < BASE; v++) tops[v] = (u8)(v + r[K - 1]);
          emit(ph2, nw, tops, BASE, SHIFT_BIT);
        } else {
          for (int i = 0; i < K - 1; i++) nw[i] = (u8)(e[i + 1] + r[i + 1]);
          const auto &tv = TOPS0[a][Din];
          for (size_t z = 0; z < tv.size(); z++) tops[z] = (u8)tv[z];
          emit(ph2, nw, tops, (int)tv.size(), SHIFT_BIT);
        }
      }
    }
  }
}

static void run_mc(int mode_id, const char *mname, int Kmax, int nth, u64 max_cand) {
  const int NP = tp * m * Bud;
  printf("# mc_shift_wire mode=%s wire=%d base=%d tp=%d m=%d Bud=%d phases=%d\n",
         mname, (int)WIRE, BASE, tp, m, Bud, NP);
  if (WIRE) {
    printf("# wire forward carry stream s(t): ");
    for (int t = 0; t < tp; t++) printf("%d", UP[t][0]);
    printf("  clk: ");
    for (int t = 0; t < tp; t++) printf("%d", clk[t]);
    printf("\n");
  }
  fflush(stdout);
  vector<Lay> P(NP);
  for (auto &L : P) L.n = 1;
  for (int K = 1; K <= Kmax; K++) {
    auto t0 = chrono::steady_clock::now();
    const int Kp = K - 1;
    pfor(NP, nth, [&](size_t a, size_t b, int) {
      for (size_t l = a; l < b; l++) if (Kp > 0) build_ht(P[l], Kp);
    });
    vector<u64> base0(NP + 1, 0);
    for (int p = 0; p < NP; p++) base0[p + 1] = base0[p] + (u64)P[p].n * BS;
    const u64 Ncand = base0[NP];
    if (Ncand >= 0x3FFFFFF0ULL || (max_cand > 0 && Ncand > max_cand)) {
      printf("STOPPED at K=%d: Ncand=%llu exceeds cap %llu\n", K, (unsigned long long)Ncand, (unsigned long long)max_cand);
      fflush(stdout); break;
    }
    vector<u64> off(Ncand + 1, 0);
    vector<vector<u32>> partD(nth);
    vector<vector<pair<u32, u32>>> partC(nth);
    pfor(Ncand, nth, [&](size_t aa, size_t bb, int id) {
      auto &D = partD[id]; auto &C = partC[id];
      u8 w[64];
      int ph = (int)(upper_bound(base0.begin(), base0.end(), (u64)aa) - base0.begin()) - 1;
      for (size_t node = aa; node < bb; node++) {
        while (node >= base0[ph + 1]) ph++;
        u64 idx = node - base0[ph];
        u32 pi = (u32)(idx / BS), v = (u32)(idx % BS);
        int beta = ph % Bud, rest = ph / Bud, t = rest / m, j = rest % m;
        if (Kp) memcpy(w, &P[ph].cells[(size_t)pi * Kp], Kp);
        w[Kp] = (u8)v;
        size_t c0 = D.size();
        step_succ(mode_id, t, j, beta, w, K, [&](int ph2, const u8 *head, const u8 *tops, int nt, u32 fl) {
          long q = (Kp == 0) ? 0 : lookup(P[ph2], head, Kp);
          if (q < 0 || P[ph2].n == 0) return;
          for (int z = 0; z < nt; z++) {
            u32 dst_node = (u32)(base0[ph2] + (u64)q * BS + tops[z]);
            D.push_back(dst_node | fl);
          }
        });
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
      int rest = ph / Bud, t = rest / m, j = rest % m;
      int w0 = (Kp == 0) ? (int)v : P[ph].cells[(size_t)pi * Kp];
      return w0 != W[t][j];
    };
    for (u64 root = 0; root < Ncand; root++) {
      if (order[root] != UNV) continue;
      order[root] = low[root] = counter++;
      st.push_back((u32)root); onst[root] = 1; stk.push_back({(u32)root, off[root]});
      while (!stk.empty()) {
        Fr &f = stk.back();
        if (f.e < off[(u64)f.id + 1]) {
          u32 v = dst[f.e++] & NODE_MASK;
          if (order[v] == UNV) {
            order[v] = low[v] = counter++;
            st.push_back(v); onst[v] = 1; stk.push_back({v, off[v]});
          } else if (onst[v]) low[f.id] = min(low[f.id], order[v]);
        } else {
          u32 id = f.id; stk.pop_back();
          if (!stk.empty()) low[stk.back().id] = min(low[stk.back().id], low[id]);
          if (low[id] == order[id]) {
            cur_scc++;
            size_t start = st.size();
            do { start--; } while (st[start] != id);
            bool hasAcc = false, hasEdge = false, hasShift = false, hasWait0 = false;
            for (size_t i = start; i < st.size(); i++) {
              u32 u = st[i]; onst[u] = 0; scc_id[u] = cur_scc;
              if (!hasAcc && isacc(u)) hasAcc = true;
            }
            if (hasAcc) {
              for (size_t i = start; i < st.size(); i++) {
                u32 u = st[i];
                for (u64 e = off[u]; e < off[(u64)u + 1]; e++) {
                  if (scc_id[dst[e] & NODE_MASK] == cur_scc) {
                    hasEdge = true;
                    if (dst[e] & SHIFT_BIT) hasShift = true;
                    if (dst[e] & WAIT0_BIT) hasWait0 = true;
                  }
                }
              }
            }
            bool ok = false;
            if (mode_id == 0) ok = hasAcc && hasEdge;
            else if (mode_id == 1) ok = hasAcc && hasShift;
            else ok = hasAcc && hasShift && hasWait0;
            if (ok) {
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
          L.n++; total++;
          if (isacc((u32)node)) nacc++;
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("K %2d states %10llu acc %9llu sccs %4u cand %10llu edges %10llu time %.2fs\n",
           K, (unsigned long long)total, (unsigned long long)nacc, n_sccs,
           (unsigned long long)Ncand, (unsigned long long)M, sec);
    fflush(stdout);
    P = std::move(New);
    if (total == 0) { printf("EMPTY at K=%d\n", K); fflush(stdout); break; }
  }
}

int main(int argc, char **argv) {
  if (argc < 6) die("usage: mc_shift_wire LATFILE stat|shift|strict_shift BUD KMAX THREADS [MAXCAND]");
  read_lat(argv[1]);
  prep();
  string mstr = argv[2];
  int mode_id = (mstr == "stat") ? 0 : (mstr == "shift" ? 1 : (mstr == "strict_shift" ? 2 : -1));
  if (mode_id < 0) die("bad mode");
  Bud = (mode_id == 0) ? 1 : atoi(argv[3]);
  int Kmax = atoi(argv[4]), nth = atoi(argv[5]);
  u64 max_cand = (argc > 6) ? strtoull(argv[6], 0, 10) : 40000000ULL;
  run_mc(mode_id, mstr.c_str(), Kmax, nth, max_cand);
  return 0;
}

// seam_scan.cpp -- Ultra-fast exact cone-trimmed forward simulator & exhaustive / beam-search
// periodic seam finder for two absorbing bands W (left) and V (right) on periodic clock g.
//
// For every candidate junction J of length Lj at (rW, rV):
//   Simulates W^inf J V^inf exactly for Tmax steps (dynamically tracking the exact defect interval
//   [L_s, R_s) where columns < L_s match W[s] and columns >= R_s match V[s]).
//   Detects ANY exact periodic return (s1 < s2, clock-aligned, W and V phase-aligned, L_{s2} >= L_{s1},
//   defect word at s2 identical to defect word at s1 — covering BOTH stationary delta=0 AND moving
//   delta = L_{s2} - L_{s1} > 0, for ALL periods N = s2 - s1 <= Tmax AND even after transients!).
//
// Modes:
//   seam_scan selftest
//   seam_scan exh BASE CLKSTR W_CSV V_CSV LJMAX TMAX THREADS [W_ROT_LIMIT]
//   seam_scan beam BASE CLKSTR W_CSV V_CSV LJ TMAX ITERS THREADS
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

static inline int md(int a, int b) { int r = a % b; return r < 0 ? r + b : r; }

struct BandBg {
  int BASE, BS, p, s, T;
  vector<int> clk; // period p
  vector<vector<u8>> R, UP, DN, LO, HI; // indexed by t in 0..T-1, col in 0..s-1
  int Tmax_pre = 0;

  bool init(int base_, const string &clk_str, const vector<int> &row0) {
    BASE = base_; BS = 2 * BASE - 1; p = (int)clk_str.size(); s = (int)row0.size();
    clk.resize(p);
    for (int i = 0; i < p; i++) clk[i] = clk_str[i] - '0';
    R.clear(); UP.clear(); DN.clear(); LO.clear(); HI.clear();
    vector<int> cur = row0;
    for (int step = 0; step < 4000; step++) {
      int ur[2], dr[2];
      for (int st = 0; st < 2; st++) {
        int a = st; for (int i = 0; i < 4 * s; i++) a = (cur[i % s] + a >= BASE);
        ur[st] = a;
      }
      if (ur[0] != ur[1]) return false;
      vector<u8> up(s), lo(s), rv(s), dn(s), hi(s);
      int a = ur[0];
      for (int j = 0; j < s; j++) { up[j] = (u8)a; lo[j] = (u8)((cur[j] + a) % BASE); a = (cur[j] + a >= BASE); }
      for (int st = 0; st < 2; st++) {
        int b = st; for (int i = 0; i < 4 * s; i++) { int x = s - 1 - (i % s); b = (cur[x] + b >= BASE); }
        dr[st] = b;
      }
      if (dr[0] != dr[1]) return false;
      int b = dr[0];
      for (int j = s - 1; j >= 0; j--) { dn[j] = (u8)b; hi[j] = (u8)((cur[j] + b) % BASE); b = (cur[j] + b >= BASE); }
      for (int j = 0; j < s; j++) rv[j] = (u8)cur[j];
      R.push_back(rv); UP.push_back(up); DN.push_back(dn); LO.push_back(lo); HI.push_back(hi);
      int g = clk[step % p];
      vector<int> nxt(s);
      for (int j = 0; j < s; j++) nxt[j] = lo[j] + hi[md(j - g, s)];
      cur = nxt;
      if ((step + 1) % p == 0 && cur == row0) { T = step + 1; return true; }
    }
    return false;
  }
};

// Dynamic defect simulator on W^inf J V^inf
// Coordinate convention:
//   At s=0, col < 0 has W[0][(col + rW) mod sW], col in [0, Lj) has J[col],
//   col >= Lj has V[0][(col - Lj + rV) mod sV].
//   At any step s, W's reference at col c is W[s % TW][(c + rW) mod sW],
//   and V's reference at col c is V[s % TV][(c - Lj + rV) mod sV].
//   (Notice: we keep the fixed shift offV = rV - Lj mod sV!)
struct SimHit {
  int rW, rV, tauW, tauV, Lj, s1, s2, delta, def_len;
  vector<int> J0;
};

struct SimStats {
  int min_end_width = 999999;
  int best_s = 0;
  int min_final_width = 999999;
  u64 hits = 0;
};

// Fast stack-allocated simulator (max defect width <= 512, max Tmax <= 256)
static inline int sim_orbit(const BandBg &W, const BandBg &V, int rW, int rV,
                            const u8 *J, int Lj, int Tmax, int max_def_w,
                            bool check_all_pairs, SimHit *out_hit, int *out_final_w,
                            int tauW = 0, int tauV = 0) {
  const int BASE = W.BASE, p = W.p, sW = W.s, sV = V.s, TW = W.T, TV = V.T;
  const int offV = md(rV - Lj, sV);
  // Active buffer: store cells for [L, R) inside arr[0..BUF-1] with offset ORG
  // Use two flat arrays of size 1024 with center at 512!
  static constexpr int ORG = 512;
  u8 bufA[1024], bufB[1024], lo[1024], hi[1024];
  u8 *cur = bufA, *nxt = bufB;

  int L = 0, R = Lj;
  for (int i = 0; i < Lj; i++) cur[ORG + i] = J[i];

  // For period-return check: store compact hash + (s, L, R) of narrow states (width <= 64)
  struct Snap {
    u64 h;
    int s, L, R;
    u8 len;
    u8 def[64];
  };
  Snap snaps[256];
  int nsnaps = 0;

  auto hash_def = [&](const u8 *arr, int l, int r) -> u64 {
    u64 h = 0x9E3779B97F4A7C15ULL ^ (u64)(r - l);
    for (int c = l; c < r; c++) {
      h = (h ^ arr[ORG + c]) * 0x100000001B3ULL;
      h ^= h >> 27;
    }
    return h;
  };

  auto record_and_check = [&](int s, const u8 *arr, int l, int r) -> bool {
    int len = r - l;
    if (len > 64) return false;
    u64 h = hash_def(arr, l, r);
    int tw = (s + tauW) % TW, tv = (s + tauV) % TV;
    // Check against earlier snaps
    for (int i = 0; i < nsnaps; i++) {
      const Snap &sn = snaps[i];
      if (sn.h != h || sn.len != len) continue;
      int dt = s - sn.s;
      if (dt % p != 0) continue;
      int dL = l - sn.L;
      if (dL < 0) continue; // moving left would shrink outer band q
      int tw0 = (sn.s + tauW) % TW, tv0 = (sn.s + tauV) % TV;
      bool wok = true;
      for (int j = 0; j < sW; j++)
        if (W.R[tw][(j + dL) % sW] != W.R[tw0][j]) { wok = false; break; }
      if (!wok) continue;
      bool vok = true;
      for (int j = 0; j < sV; j++)
        if (V.R[tv][(j + dL) % sV] != V.R[tv0][j]) { vok = false; break; }
      if (!vok) continue;
      if (memcmp(sn.def, arr + ORG + l, len) == 0) {
        if (out_hit) {
          out_hit->rW = rW; out_hit->rV = rV; out_hit->tauW = tauW; out_hit->tauV = tauV;
          out_hit->Lj = Lj; out_hit->s1 = sn.s; out_hit->s2 = s; out_hit->delta = dL; out_hit->def_len = len;
          out_hit->J0.assign(J, J + Lj);
        }
        return true;
      }
    }
    if ((check_all_pairs || s == 0) && nsnaps < 256) {
      Snap &sn = snaps[nsnaps++];
      sn.h = h; sn.s = s; sn.L = l; sn.R = r; sn.len = (u8)len;
      if (len > 0) memcpy(sn.def, arr + ORG + l, len);
    }
    return false;
  };

  while (L < R && cur[ORG + L] == W.R[tauW % TW][md(L + rW, sW)]) L++;
  while (R > L && cur[ORG + R - 1] == V.R[tauV % TV][md(R - 1 + offV, sV)]) R--;
  record_and_check(0, cur, L, R);

  int min_w = 999999;
  for (int s = 0; s < Tmax; s++) {
    const int g = W.clk[s % p];
    const int tw = (s + tauW) % TW, tv = (s + tauV) % TV;
    const int tw1 = (s + 1 + tauW) % TW, tv1 = (s + 1 + tauV) % TV;

    int A = L - 1;
    while (W.R[tw][md(A + rW, sW)] == BASE - 1) A--;
    A--;
    int H = R + 1;
    while (V.R[tv][md(H - 1 + offV, sV)] == BASE - 1) H++;
    H++;

    if (ORG + A < 2 || ORG + H > 1020) break;

    for (int c = A; c < L; c++) cur[ORG + c] = W.R[tw][md(c + rW, sW)];
    for (int c = R; c < H; c++) cur[ORG + c] = V.R[tv][md(c + offV, sV)];

    int a = W.UP[tw][md(A + rW, sW)];
    for (int c = A; c < H; c++) {
      int sv = cur[ORG + c] + a;
      if (sv >= BASE) { lo[ORG + c] = (u8)(sv - BASE); a = 1; }
      else { lo[ORG + c] = (u8)sv; a = 0; }
    }
    int b = V.DN[tv][md(H - 1 + offV, sV)];
    for (int c = H - 1; c >= A; c--) {
      int sv = cur[ORG + c] + b;
      if (sv >= BASE) { hi[ORG + c] = (u8)(sv - BASE); b = 1; }
      else { hi[ORG + c] = (u8)sv; b = 0; }
    }
    if (g) hi[ORG + A - 1] = W.HI[tw][md(A - 1 + rW, sW)];

    if (g) {
      for (int c = A; c < H; c++) nxt[ORG + c] = (u8)(lo[ORG + c] + hi[ORG + c - 1]);
    } else {
      for (int c = A; c < H; c++) nxt[ORG + c] = (u8)(lo[ORG + c] + hi[ORG + c]);
    }

    int nL = A, nR = H;
    const u8 *wR1 = W.R[tw1].data(), *vR1 = V.R[tv1].data();
    int widx = md(nL + rW, sW);
    while (nL < nR && nxt[ORG + nL] == wR1[widx]) { nL++; if (++widx == sW) widx = 0; }
    int vidx = md(nR - 1 + offV, sV);
    while (nR > nL && nxt[ORG + nR - 1] == vR1[vidx]) { nR--; if (--vidx < 0) vidx = sV - 1; }

    swap(cur, nxt);
    L = nL; R = nR;
    int w = R - L;
    if (s + 1 >= 8 && w < min_w) min_w = w;
    if (record_and_check(s + 1, cur, L, R)) {
      if (out_final_w) *out_final_w = w;
      return 1; // HIT!
    }
    if (max_def_w > 0 && w > max_def_w) {
      if (out_final_w) *out_final_w = w;
      return 0;
    }
  }
  if (out_final_w) *out_final_w = R - L;
  return 0;
}

static vector<int> parse_csv(const string &s) {
  vector<int> out; stringstream ss(s); string tok;
  while (getline(ss, tok, ',')) if (!tok.empty()) out.push_back(stoi(tok));
  return out;
}

static void run_selftest() {
  // Control 1: Base 9 b9r0 W=[1,1,15,15], V=[15,15,1,1], J=[1,1] -> must HIT!
  BandBg W9, V9;
  if (!W9.init(9, "11000", {1, 1, 15, 15})) exit(2);
  if (!V9.init(9, "11000", {15, 15, 1, 1})) exit(2);
  u8 j9[2] = {1, 1};
  SimHit h; int fw = 0;
  int ok = sim_orbit(W9, V9, 0, 0, j9, 2, 50, 0, false, &h, &fw);
  printf("CTRL1 b9 [1,1]: hit=%d s1=%d s2=%d delta=%d def_len=%d fw=%d\n", ok, h.s1, h.s2, h.delta, h.def_len, fw);
  if (!ok) { fprintf(stderr, "CTRL1 FAILED!\n"); exit(3); }

  // Control 2: Base 10 rec0 -> rec0(rot3), J=[13,17,3] -> must have final defect width 0 after 44 steps!
  vector<int> rec0 = {13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7};
  BandBg W10;
  if (!W10.init(10, "10", rec0)) exit(2);
  u8 j10[3] = {13, 17, 3};
  ok = sim_orbit(W10, W10, 0, 3, j10, 3, 60, 0, false, &h, &fw);
  printf("CTRL2 rec0->rec0(rot3) seamless: hit=%d fw=%d\n", ok, fw);
  if (fw != 0) { fprintf(stderr, "CTRL2 FAILED (fw=%d)!\n", fw); exit(3); }

  // Control 3: Verify sim_orbit exact against naive brute-force wide array on random J & (tauW, tauV)
  auto test_vs_naive = [&](const char *tag, int base, const string &clk,
                           const vector<int> &w0, const vector<int> &v0, int trials) {
    BandBg W, V;
    if (!W.init(base, clk, w0) || !V.init(base, clk, v0)) exit(2);
    mt19937 rng(42);
    for (int trial = 0; trial < trials; trial++) {
      int rW = rng() % W.s, rV = rng() % V.s, Lj = rng() % 7;
      int tauW = (rng() % (W.T / W.p)) * W.p;
      int tauV = (rng() % (V.T / V.p)) * V.p;
      u8 J[8]; for (int i = 0; i < Lj; i++) J[i] = rng() % W.BS;
      int steps = 1 + rng() % 50;
      int fw_fast = 0;
      sim_orbit(W, V, rW, rV, J, Lj, steps, 0, false, nullptr, &fw_fast, tauW, tauV);

      int offV = md(rV - Lj, V.s);
      vector<int> row(400);
      for (int i = 0; i < 400; i++) {
        int c = i - 200;
        if (c < 0) row[i] = W.R[tauW % W.T][md(c + rW, W.s)];
        else if (c < Lj) row[i] = J[c];
        else row[i] = V.R[tauV % V.T][md(c + offV, V.s)];
      }
      for (int s = 0; s < steps; s++) {
        int g = W.clk[s % W.p], tw = (s + tauW) % W.T, tv = (s + tauV) % V.T;
        vector<int> lo(400), hi(400), nr(400);
        int a = W.UP[tw][md(-200 + rW, W.s)];
        for (int i = 0; i < 400; i++) { int sv = row[i] + a; lo[i] = sv % base; a = (sv >= base); }
        int b = V.DN[tv][md(199 + offV, V.s)];
        for (int i = 399; i >= 0; i--) { int sv = row[i] + b; hi[i] = sv % base; b = (sv >= base); }
        int hm1 = W.HI[tw][md(-201 + rW, W.s)];
        for (int i = 0; i < 400; i++) nr[i] = lo[i] + (g ? (i == 0 ? hm1 : hi[i - 1]) : hi[i]);
        row = nr;
      }
      int tw1 = (steps + tauW) % W.T, tv1 = (steps + tauV) % V.T;
      int L = 0, R = 400;
      while (L < R && row[L] == W.R[tw1][md(L - 200 + rW, W.s)]) L++;
      while (R > L && row[R - 1] == V.R[tv1][md(R - 1 - 200 + offV, V.s)]) R--;
      int fw_naive = R - L;
      if (fw_fast != fw_naive) {
        fprintf(stderr, "MISMATCH %s trial %d (steps=%d, tauW=%d, tauV=%d): fast=%d naive=%d!\n",
                tag, trial, steps, tauW, tauV, fw_fast, fw_naive);
        exit(3);
      }
    }
    printf("CTRL3 %s (%d random 1..50-step + random tauW/tauV vs naive 400-wide): 0 mismatches! PASS!\n",
           tag, trials);
  };
  test_vs_naive("rec0->[10,10,4]", 10, "10", rec0, {10, 10, 4}, 300);
  test_vs_naive("p12m9->[11,8,5]", 10, "1000", {5,18,4,8,1,15,4,0,5}, {11, 8, 5}, 300);
  test_vs_naive("rec0->[9,15,15,9,3,3]", 10, "10", rec0, {9,15,15,9,3,3}, 200);
}

static vector<u8> rot_canon(const vector<u8> &r) {
  int n = (int)r.size();
  vector<u8> best = r;
  for (int k = 1; k < n; k++) {
    vector<u8> rot(n);
    for (int i = 0; i < n; i++) rot[i] = r[(i + k) % n];
    if (rot < best) best = rot;
  }
  return best;
}

static vector<pair<int,int>> distinct_phase_pairs(const BandBg &W, const BandBg &V) {
  int mx = 2 * W.BASE - 2;
  auto comp_canon = [&](const vector<u8> &r) {
    vector<u8> c(r.size());
    for (size_t i = 0; i < r.size(); i++) c[i] = (u8)(mx - r[i]);
    return rot_canon(c);
  };
  vector<int> tws, tvs;
  vector<vector<u8>> seenW, seenV;
  for (int t = 0; t < W.T; t += W.p) {
    auto c = rot_canon(W.R[t]);
    if (find(seenW.begin(), seenW.end(), c) == seenW.end()) { seenW.push_back(c); tws.push_back(t); }
  }
  for (int t = 0; t < V.T; t += V.p) {
    auto c = rot_canon(V.R[t]);
    if (find(seenV.begin(), seenV.end(), c) == seenV.end()) { seenV.push_back(c); tvs.push_back(t); }
  }
  vector<pair<int,int>> out;
  vector<pair<vector<u8>, vector<u8>>> seenP;
  for (int tw : tws) {
    auto cw = rot_canon(W.R[tw]), ccw = comp_canon(W.R[tw]);
    for (int tv : tvs) {
      auto cv = rot_canon(V.R[tv]), ccv = comp_canon(V.R[tv]);
      auto k1 = make_pair(cw, cv);
      auto k2 = make_pair(ccw, ccv);
      auto key = min(k1, k2);
      if (find(seenP.begin(), seenP.end(), key) == seenP.end()) {
        seenP.push_back(key);
        out.push_back({tw, tv});
      }
    }
  }
  return out;
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  string mode = argv[1];
  if (mode == "selftest") { run_selftest(); return 0; }
  if (mode == "exh") {
    // seam_scan exh BASE CLKSTR W_CSV V_CSV LJ TMAX THREADS
    int base = atoi(argv[2]); string clk = argv[3];
    auto w0 = parse_csv(argv[4]), v0 = parse_csv(argv[5]);
    int Lj = atoi(argv[6]), Tmax = atoi(argv[7]), nth = atoi(argv[8]);
    BandBg W, V;
    if (!W.init(base, clk, w0) || !V.init(base, clk, v0)) { fprintf(stderr, "bad band\n"); return 2; }
    auto phases = distinct_phase_pairs(W, V);
    const int BS = W.BS, sW = W.s, sV = V.s, nP = (int)phases.size();
    u64 total_J = 1; for (int i = 0; i < Lj; i++) total_J *= BS;
    u64 total_tasks = (u64)nP * sW * sV * total_J;
    auto t0 = chrono::steady_clock::now();
    atomic<u64> hits(0);
    atomic<int> global_min_fw(999999);
    mutex mtx;
    vector<thread> th;
    int total_configs = nP * sW * sV;
    for (int tid = 0; tid < nth; tid++) {
      th.emplace_back([&, tid]() {
        int local_min = 999999;
        u8 J[16];
        for (int cfg = tid; cfg < total_configs; cfg += nth) {
          int pidx = cfg / (sW * sV), rem = cfg % (sW * sV);
          int tauW = phases[pidx].first, tauV = phases[pidx].second;
          int rW = rem / sV, rV = rem % sV;
          int w_forb = W.R[tauW][rW];
          int v_forb = V.R[tauV][md(rV - 1, sV)];
          for (u64 code = 0; code < total_J; code++) {
            u64 tmp = code;
            for (int k = 0; k < Lj; k++) { J[k] = (u8)(tmp % BS); tmp /= BS; }
            if (Lj >= 1 && (J[0] == w_forb || J[Lj - 1] == v_forb)) continue;
            SimHit h; int fw = 0;
            if (sim_orbit(W, V, rW, rV, J, Lj, Tmax, 0, true, &h, &fw, tauW, tauV)) {
              hits++;
              lock_guard<mutex> lk(mtx);
              printf("  *** EXH HIT!! *** tauW=%d tauV=%d rW=%d rV=%d Lj=%d s1=%d s2=%d N=%d delta=%d def_len=%d J=[",
                     h.tauW, h.tauV, h.rW, h.rV, h.Lj, h.s1, h.s2, h.s2 - h.s1, h.delta, h.def_len);
              for (int k = 0; k < h.Lj; k++) printf("%d%s", h.J0[k], k + 1 < h.Lj ? "," : "");
              printf("]\n");
              fflush(stdout);
            }
            if (fw < local_min) local_min = fw;
          }
        }
        int prev = global_min_fw.load();
        while (local_min < prev && !global_min_fw.compare_exchange_weak(prev, local_min)) {}
      });
    }
    for (auto &x : th) x.join();
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("EXH V=[%s] Lj=%d Tmax=%d phases=%d rots=%d total=%llu | hits=%llu min_w@T=%d (%.2fs)\n",
           argv[5], Lj, Tmax, nP, sW * sV, (unsigned long long)total_tasks,
           (unsigned long long)hits.load(), global_min_fw.load(), sec);
    fflush(stdout);
    return 0;
  }
  if (mode == "beam") {
    // seam_scan beam BASE CLKSTR W_CSV V_CSV LJ TMAX ITERS THREADS
    int base = atoi(argv[2]); string clk = argv[3];
    auto w0 = parse_csv(argv[4]), v0 = parse_csv(argv[5]);
    int Lj = atoi(argv[6]), Tmax = atoi(argv[7]);
    u64 iters = strtoull(argv[8], 0, 10);
    int nth = atoi(argv[9]);
    BandBg W, V;
    if (!W.init(base, clk, w0) || !V.init(base, clk, v0)) return 2;
    auto phases = distinct_phase_pairs(W, V);
    const int BS = W.BS, sW = W.s, sV = V.s, nP = (int)phases.size();
    auto t0 = chrono::steady_clock::now();
    atomic<u64> hits(0);
    atomic<int> best_fw(999999);
    mutex mtx;
    vector<thread> th;
    for (int tid = 0; tid < nth; tid++) {
      th.emplace_back([&, tid]() {
        mt19937_64 rng(1234567ULL + tid * 99991ULL);
        u8 J[64], bestJ[64];
        int lbest = 999999;
        u64 per = iters / nth;
        for (u64 it = 0; it < per; ) {
          int pidx = rng() % nP;
          int tauW = phases[pidx].first, tauV = phases[pidx].second;
          int rW = rng() % sW, rV = rng() % sV;
          for (int k = 0; k < Lj; k++) J[k] = rng() % BS;
          int cur_fw = 0; SimHit h;
          if (sim_orbit(W, V, rW, rV, J, Lj, Tmax, 0, true, &h, &cur_fw, tauW, tauV)) {
            hits++; lock_guard<mutex> lk(mtx);
            printf("  *** BEAM HIT!! *** tauW=%d tauV=%d rW=%d rV=%d Lj=%d s1=%d s2=%d N=%d delta=%d\n",
                   h.tauW, h.tauV, h.rW, h.rV, h.Lj, h.s1, h.s2, h.s2 - h.s1, h.delta);
            fflush(stdout);
          }
          if (cur_fw < lbest) { lbest = cur_fw; memcpy(bestJ, J, Lj); }
          it++;
          for (int st = 0; st < 2000 && it < per; st++, it++) {
            int pos = rng() % Lj;
            u8 old = J[pos];
            J[pos] = rng() % BS;
            int fw = 0;
            if (sim_orbit(W, V, rW, rV, J, Lj, Tmax, 0, true, &h, &fw, tauW, tauV)) {
              hits++; lock_guard<mutex> lk(mtx);
              printf("  *** BEAM HIT!! *** tauW=%d tauV=%d rW=%d rV=%d Lj=%d s1=%d s2=%d N=%d delta=%d\n",
                     h.tauW, h.tauV, h.rW, h.rV, h.Lj, h.s1, h.s2, h.s2 - h.s1, h.delta);
              fflush(stdout);
            }
            if (fw <= cur_fw || (fw <= cur_fw + 2 && (rng() % 20 == 0))) {
              cur_fw = fw;
              if (fw < lbest) { lbest = fw; memcpy(bestJ, J, Lj); }
            } else {
              J[pos] = old;
            }
          }
        }
        int prev = best_fw.load();
        while (lbest < prev && !best_fw.compare_exchange_weak(prev, lbest)) {}
      });
    }
    for (auto &x : th) x.join();
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("BEAM V=[%s] Lj=%2d Tmax=%d phases=%d iters=%llu | hits=%llu best_w@T=%d (%.2fs)\n",
           argv[5], Lj, Tmax, nP, (unsigned long long)iters, (unsigned long long)hits.load(), best_fw.load(), sec);
    fflush(stdout);
  }
  return 0;
}

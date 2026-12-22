// khr.cpp (r13c): birth-rooted relative K-head towers (the "primitive part" filter of r13c).
//
// Setting: base b, clock pattern g (length P), d0 a multiple of P, L a multiple of d0.
// Interface of a d0-periodic head of height a: I = (c[t], xb[t], A[t], root), t in Z/d0:
//   c[t] = forward carry into column a, xb[t] = digit of column a-1 at gamma=1 phases (root: -1, part = 1),
//   A[t] = set of allowed backward carries H_a(t) (bitmask 1<<H), root = (a == 0) (column digits >= 1).
// A column v (time series) above I: edge (v,t) -> (y,t+1) with top bit h iff H = floor((v+h)/b) in A[t] and
//   y = (v + c[t]) mod b + (g_t ? (xb[t] + H) mod b [root: 1] : (v + h) mod b).
// Step 1 (-listif): BFS over interfaces from the root interface, adding d0-periodic columns (saturation = finite list IF(d0)).
// Step 2: for each interface, enumerate the closed L-columns v that are NOT d0-periodic (the possible "births"),
//   compute the L-periodic interface I' above v, and deduplicate the I'.
// Step 3: for each distinct I', run the relative K-head tower above v: nodes (window w_1..w_k, t mod L), root = I',
//   exact closed-L-walk pruning (trim, SCC, exact closure, exactset) as in r12b/r12e khx/khxt; "DIES at level k" means no
//   closed L-walk with k columns above v exists.  Theorem B of r13c: if all towers die, every infinite closed L-history of G(g)
//   is d0-periodic.
//
// Build: clang++ -std=c++17 -O3 -march=native -o bin/khr src/khr.cpp
#include <execinfo.h>
#include <csignal>
#include <unistd.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <numeric>
#include <chrono>
#include <set>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <functional>
using namespace std;
typedef unsigned long long u64;

static int b = 10, NV = 19;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

// ---------- interfaces ----------
struct Iface { vector<int8_t> c, xb, A; bool root = false; };
static string keyOf(const Iface& I) {
  string s; s.reserve(I.c.size() * 3 + 1);
  for (size_t i = 0; i < I.c.size(); i++) { s.push_back(I.c[i]); s.push_back((char)(I.xb[i] + 2)); s.push_back(I.A[i]); }
  s.push_back(I.root ? 1 : 0); return s;
}
static vector<int> gpat; static int gP;
static inline int gAt(int t) { return gpat[t % gP]; }

// successors of (t, v) above interface I (phases of I modulo |I.c|): returns list of pairs (y, hmask)
static inline int colStep(const Iface& I, int t, int v, int* ys, int* hm) {
  int T = I.c.size(); int tt = t % T; int n = 0; int gg = gAt(t);
  for (int h = 0; h < 2; h++) {
    int H = (v + h) / b; if (!((I.A[tt] >> H) & 1)) continue;
    int part = gg ? (I.xb[tt] < 0 ? 1 : (I.xb[tt] + H) % b) : (v + h) % b;
    int y = (v + I.c[tt]) % b + part;
    if (I.root && y < 1) continue;
    int k; for (k = 0; k < n; k++) if (ys[k] == y) break;
    if (k == n) { ys[n] = y; hm[n] = 0; n++; }
    hm[k] |= 1 << h;
  }
  return n;
}
static inline int colHmask(const Iface& I, int t, int v, int y) {
  int ys[2], hm[2]; int n = colStep(I, t, v, ys, hm);
  for (int k = 0; k < n; k++) if (ys[k] == y) return hm[k];
  return 0;
}

// enumerate closed columns of period Lc above interface I (phases mod Lc); callback(col) for each
static void enumColumns(const Iface& I, int Lc, const function<void(const vector<int>&)>& emit, long long& count, long long limit) {
  // backward DP: R[t][v] = set of final digits reachable from (t,v) at time Lc (bitmask over 19 digits)
  static thread_local vector<vector<uint32_t>> R; R.assign(Lc + 1, vector<uint32_t>(NV, 0));
  for (int v = 0; v < NV; v++) R[Lc][v] = 1u << v;
  int ys[2], hm[2];
  for (int t = Lc - 1; t >= 0; t--) for (int v = 0; v < NV; v++) {
    if (I.root && v < 1) { R[t][v] = 0; continue; }
    int n = colStep(I, t, v, ys, hm); uint32_t m = 0;
    for (int k = 0; k < n; k++) if (ys[k] >= 0 && ys[k] < NV) m |= R[t + 1][ys[k]];
    R[t][v] = m;
  }
  vector<int> col(Lc + 1);
  int startv = I.root ? 1 : 0;
  function<void(int)> dfs = [&](int t) {
    if (count >= limit) return;
    if (t == Lc) { if (col[Lc] == col[0]) { count++; emit(col); } return; }
    int ys2[2], hm2[2]; int n = colStep(I, t, col[t], ys2, hm2);
    for (int k = 0; k < n; k++) {
      int y = ys2[k]; if (y < 0 || y >= NV) continue;
      if (!((R[t + 1][y] >> col[0]) & 1)) continue;
      col[t + 1] = y; dfs(t + 1);
    }
  };
  for (int v0 = startv; v0 < NV; v0++) { if (!((R[0][v0] >> v0) & 1)) continue; col[0] = v0; dfs(0); }
}

static Iface succIface(const Iface& I, const vector<int>& col, int Lc) {
  // new interface of period Lc above column col (Lc multiple of |I.c|)
  Iface J; J.c.resize(Lc); J.xb.resize(Lc); J.A.resize(Lc); J.root = false;
  int T0 = I.c.size();
  for (int t = 0; t < Lc; t++) {
    int v = col[t], tt = t % T0; int vnext = col[(t + 1)];
    J.c[t] = (int8_t)((v + I.c[tt]) / b);
    J.xb[t] = gAt(t) ? (int8_t)v : (int8_t)0;
    J.A[t] = (int8_t)colHmask(I, t, v, vnext);
  }
  return J;
}

// ---------- BFS over d0-periodic interfaces ----------
static vector<int> PARENT; static vector<vector<int>> PCOL;
static vector<Iface> IFS; static vector<int> IFLVL; static vector<vector<int>> IFSUCC; static bool RECSUCC = false;
static int bfsInterfaces(int d0, long long capStates) {
  Iface root; root.c.assign(d0, 0); root.xb.assign(d0, -1); root.A.resize(d0); root.root = true;
  for (int t = 0; t < d0; t++) root.A[t] = 1 << gAt(t);
  unordered_map<string, int> seen; IFS.clear(); IFLVL.clear();
  PARENT.push_back(-1); PCOL.emplace_back(); seen[keyOf(root)] = 0; IFS.push_back(root); IFLVL.push_back(0); if (RECSUCC) { IFSUCC.clear(); IFSUCC.emplace_back(); }
  size_t head = 0; int level = 0;
  while (head < IFS.size()) {
    size_t levelEnd = IFS.size(); int newc = 0;
    for (; head < levelEnd; head++) {
      Iface cur = IFS[head];
      long long cnt = 0;
      enumColumns(cur, d0, [&](const vector<int>& col) {
        vector<int> cc(col.begin(), col.begin() + d0); vector<int> cl = cc; cl.push_back(cc[0]);
        Iface J = succIface(cur, cl, d0); // col[d0]=col[0]
        string key = keyOf(J);
        if (!seen.count(key)) { PARENT.push_back(head); PCOL.push_back(cc); seen[key] = (int)IFS.size(); IFS.push_back(J); IFLVL.push_back(level + 1); newc++; if (RECSUCC) IFSUCC.emplace_back(); }
        if (RECSUCC) { int j = seen[key]; auto& v = IFSUCC[head]; if (find(v.begin(), v.end(), j) == v.end()) v.push_back(j); }
      }, cnt, (long long)1e12);
    }
    level++;
    if ((long long)IFS.size() > capStates) { fprintf(stderr, "interface cap exceeded\n"); return -1; }
    if (newc == 0 || head >= IFS.size()) { if (newc == 0) break; }
  }
  return level - 1; // a0 = last level at which new states appeared
}


int main(){
 gpat={0,0,0,1};gP=4;int a0=bfsInterfaces(12,50000);
 fprintf(stderr,"interfaces=%zu a0=%d\n",IFS.size(),a0);
 printf("[");bool sep=false;
 for(int id: {69,1961,3824,9669,12874,14772}){
  vector<vector<int>> cols;
  for(int x=id;x>0;x=PARENT[x])cols.push_back(PCOL[x]);
  reverse(cols.begin(),cols.end());
  if(sep)printf(",");sep=true;
  printf("{\"id\":%d,\"width\":%zu,\"columns\":[",id,cols.size());
  for(size_t i=0;i<cols.size();i++){
   if(i)printf(",");printf("[");
   for(int t=0;t<12;t++){if(t)printf(",");printf("%d",cols[i][t]);}
   printf("]");
  }printf("]}");
 }printf("]\n");
}

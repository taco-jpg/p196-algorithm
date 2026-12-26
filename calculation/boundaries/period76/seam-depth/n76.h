// Independent C++ model of the Lean MovingWall checker + N76 fixture (base 10).
// Mirrors mw.py / lean/P196/Bands/MovingWall/{Norm,Step,Cert}.lean exactly.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> V;

struct Phase { int t, pB, pJL, pJR, pC; V B, U, left, right, Vb, C; };
static vector<Phase> PH;

static void load_phases(const char* fn) {
    FILE* f = fopen(fn, "r");
    if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(1); }
    int n; fscanf(f, "%d", &n);
    PH.resize(n);
    for (int i = 0; i < n; i++) {
        Phase& p = PH[i];
        fscanf(f, "%d %d %d %d %d", &p.t, &p.pB, &p.pJL, &p.pJR, &p.pC);
        V* fields[6] = {&p.B, &p.U, &p.left, &p.right, &p.Vb, &p.C};
        for (int k = 0; k < 6; k++) {
            int l; fscanf(f, "%d", &l);
            fields[k]->resize(l);
            for (int j = 0; j < l; j++) fscanf(f, "%d", &(*fields[k])[j]);
        }
    }
    fclose(f);
}

static inline int norm_into(const V& w, int c, V& out) {
    out.clear();
    for (int v : w) { int s = v + c; out.push_back(s % 10); c = s / 10; }
    return c;
}
static inline V rev(const V& a) { return V(a.rbegin(), a.rend()); }
static inline void app(V& a, const V& b) { a.insert(a.end(), b.begin(), b.end()); }

struct Comps {
    V DB, XU1, YU, DJ, XV1, YV, DC, XVb1, YVb, DJb, XUb1, YUb, DBb;
    int eB, cU, eJ, cV, eC, cVb, eJb, cUb, gam;
};

static void comps(const V& B, const V& U, const V& J, const V& Vb, const V& C, Comps& d) {
    V tmp;
    d.eB = norm_into(B, 0, d.DB);
    d.cU = norm_into(U, d.eB, d.XU1);
    norm_into(U, d.cU, d.YU);
    d.eJ = norm_into(J, d.cU, d.DJ);
    d.cV = norm_into(Vb, d.eJ, d.XV1);
    norm_into(Vb, d.cV, d.YV);
    d.eC = norm_into(C, d.cV, d.DC);
    V Vr = rev(Vb);
    d.cVb = norm_into(Vr, d.eC, d.XVb1);
    norm_into(Vr, d.cVb, d.YVb);
    V Jr = rev(J);
    d.eJb = norm_into(Jr, d.cVb, d.DJb);
    V Ur = rev(U);
    d.cUb = norm_into(Ur, d.eJb, d.XUb1);
    norm_into(Ur, d.cUb, d.YUb);
    V Br = rev(B);
    d.gam = norm_into(Br, d.cUb, d.DBb);
}

// nextJ only (what the seam search needs) plus optional full background check
// returns true if the *full* Lean edge check passes for phase t given seam Q and target seam Z
static void next_J(const Phase& p, const V& J, Comps& d, V& nJ) {
    comps(p.B, p.U, J, p.Vb, p.C, d);
    int g = d.gam;
    // low = YU ++ DJ ++ XV1 ; high = rev(YUb[:g]) ++ rev(Mhi) ++ rev(YVb[g:]),  Mhi = DJb ++ XUb1
    V low = d.YU; app(low, d.DJ); app(low, d.XV1);
    V high;
    for (int i = g - 1; i >= 0; i--) high.push_back(d.YUb[i]);
    for (int i = (int)d.XUb1.size() - 1; i >= 0; i--) high.push_back(d.XUb1[i]);
    for (int i = (int)d.DJb.size() - 1; i >= 0; i--) high.push_back(d.DJb[i]);
    for (int i = (int)d.YVb.size() - 1; i >= g; i--) high.push_back(d.YVb[i]);
    size_t n = min(low.size(), high.size());
    nJ.resize(n);
    for (size_t i = 0; i < n; i++) nJ[i] = low[i] + high[i];
}

static inline V rp(const V& W, int q) { V r; for (int i = 0; i < q; i++) app(r, W); return r; }

// full check of the background parts (nU,nV,nB,nC, palindrome guard) -- should always hold
static bool background_ok(const Phase& p, const Phase& q, const V& J) {
    Comps d; comps(p.B, p.U, J, p.Vb, p.C, d);
    int g = d.gam;
    V Rext = d.DBb; if (g) Rext.push_back(1);
    V Lext = d.DB; app(Lext, d.XU1);
    // palindrome guard
    V a = Lext; app(a, d.YU);
    size_t m = Rext.size() + p.U.size();
    V rhs = rev(Rext); V yub = rev(d.YUb); app(rhs, yub);
    bool eq = (a.size() >= m) && (rhs.size() == m);
    if (eq) for (size_t i = 0; i < m; i++) if (a[i] != rhs[i]) { eq = false; break; }
    if (eq) return false;
    // nU
    V rotYUb(d.YUb.begin() + g, d.YUb.end()); rotYUb.insert(rotYUb.end(), d.YUb.begin(), d.YUb.begin() + g);
    V nU(p.U.size()); for (size_t i = 0; i < nU.size(); i++) nU[i] = d.YU[i] + rotYUb[rotYUb.size() - 1 - i];
    if (nU != q.U) return false;
    V rotYVb(d.YVb.begin() + g, d.YVb.end()); rotYVb.insert(rotYVb.end(), d.YVb.begin(), d.YVb.begin() + g);
    V nV(p.Vb.size()); for (size_t i = 0; i < nV.size(); i++) nV[i] = d.YV[i] + rotYVb[rotYVb.size() - 1 - i];
    if (nV != q.Vb) return false;
    // nB = zipWith Lext (rev Rext ++ rev(YUb.drop g))
    V hb = rev(Rext); for (int i = (int)d.YUb.size() - 1; i >= g; i--) hb.push_back(d.YUb[i]);
    size_t n = min(Lext.size(), hb.size());
    V nB(n); for (size_t i = 0; i < n; i++) nB[i] = Lext[i] + hb[i];
    V wantB = q.B; app(wantB, rp(q.U, p.pB));
    if (nB != wantB) return false;
    // nC = pairs(YV ++ Kmid ++ YVb.take g)
    V mid = d.YV; app(mid, d.DC); app(mid, d.XVb1); for (int i = 0; i < g; i++) mid.push_back(d.YVb[i]);
    V nC(mid.size()); for (size_t i = 0; i < mid.size(); i++) nC[i] = mid[i] + mid[mid.size() - 1 - i];
    V wantC = rp(q.Vb, p.pC); app(wantC, q.C); app(wantC, rp(rev(q.Vb), p.pC));
    if (nC != wantC) return false;
    return true;
}

// guarded successor of seam Q at phase t (0 <= t < 76 uses pieces(t), pieces(t+1)).
// returns false if the prefix/suffix guards fail (or length mismatch); on success Z = next seam (same width).
static bool succ(int t, const V& Q, V& Z, bool check_bg = false) {
    const Phase& p = PH[t]; const Phase& q = PH[t + 1];
    V J = p.left; app(J, Q); app(J, p.right);
    Comps d; V nJ; next_J(p, J, d, nJ);
    V pre = rp(q.U, p.pJL); app(pre, q.left);
    V suf = q.right; app(suf, rp(q.Vb, p.pJR));
    if (nJ.size() < pre.size() + suf.size()) return false;
    for (size_t i = 0; i < pre.size(); i++) if (nJ[i] != pre[i]) return false;
    size_t off = nJ.size() - suf.size();
    for (size_t i = 0; i < suf.size(); i++) if (nJ[off + i] != suf[i]) return false;
    Z.assign(nJ.begin() + pre.size(), nJ.begin() + off);
    if (Z.size() != Q.size()) return false;
    if (check_bg && !background_ok(p, q, J)) { fprintf(stderr, "BACKGROUND MISMATCH at t=%d\n", t); exit(2); }
    return true;
}

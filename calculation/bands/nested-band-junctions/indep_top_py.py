#!/usr/bin/env python3
"""
Self-contained independent plain-Python verifier and genuine big-integer selftest
for top_band_mc2.cpp (R^V_stat_K and R^V_strict_shift_K top-anchored relaxations).

Usage:
  python3 calculation/bands/nested-band-junctions/indep_top_py.py selftest
  python3 calculation/bands/nested-band-junctions/indep_top_py.py BASE CLK ROW_CSV MODE BUD KMAX [jE]
"""
import random, sys


def make_band_table(base, clk_str, row0):
    p = len(clk_str)
    cl = [int(c) for c in clk_str]
    sV = len(row0)
    V, UP, DN, EV, RV = [], [], [], [], []
    cur = list(row0)
    for step in range(2000):
        res = []
        for st in (0, 1):
            a = st
            for i in range(4 * sV):
                a = 1 if cur[i % sV] + a >= base else 0
            res.append(a)
        assert res[0] == res[1], "not UP absorbing"
        a = res[0]; up = [0] * sV; ev = [0] * sV
        for j in range(sV):
            up[j] = a; ev[j] = (cur[j] + a) % base; a = 1 if cur[j] + a >= base else 0
        res = []
        for st in (0, 1):
            b = st
            for i in range(4 * sV):
                x = sV - 1 - (i % sV)
                b = 1 if cur[x] + b >= base else 0
            res.append(b)
        assert res[0] == res[1], "not DN absorbing"
        b = res[0]; dn = [0] * sV; rv = [0] * sV
        for j in range(sV - 1, -1, -1):
            dn[j] = b; rv[j] = (cur[j] + b) % base; b = 1 if cur[j] + b >= base else 0
        V.append(cur); UP.append(up); DN.append(dn); EV.append(ev); RV.append(rv)
        g = cl[step % p]
        cur = [ev[j] + rv[(j - g) % sV] for j in range(sV)]
        if (step + 1) % p == 0 and cur == list(row0):
            T = step + 1
            break
    clk = [cl[t % p] for t in range(T)]
    LIM = 3 * sV
    AOK = [[[0, 0] for _ in range(sV)] for _ in range(T)]
    EV0 = [[[0, 0] for _ in range(sV)] for _ in range(T)]
    DIN = [[1 if V[t][j] + DN[t][j] >= base else 0 for j in range(sV)] for t in range(T)]
    for t in range(T):
        g = clk[t]; tn = (t + 1) % T
        for jE in range(sV):
            for a_top in (0, 1):
                ac = a_top; ok = True; ev0 = -1
                for l in range(LIM + 1):
                    col = (jE + l) % sV
                    s = V[t][col] + ac; evl = s % base; ac = 1 if s >= base else 0
                    if l == 0:
                        ev0 = evl
                    elif evl + RV[t][(jE + l - g) % sV] != V[tn][col]:
                        ok = False
                EV0[t][jE][a_top] = ev0
                AOK[t][jE][a_top] = 1 if ok else 0
    return dict(base=base, T=T, sV=sV, clk=clk, V=V, UP=UP, DN=DN, EV=EV, RV=RV, AOK=AOK, EV0=EV0, DIN=DIN)


def py_top_succ(B, t, jE, u_topfirst, do_shift):
    base = B["base"]; g = B["clk"][t]; tn = (t + 1) % B["T"]
    K = len(u_topfirst)
    w = list(u_topfirst)[::-1]
    b = B["DIN"][t][jE]
    r = [0] * K
    for i in range(K - 1, -1, -1):
        s = w[i] + b; r[i] = s % base; b = 1 if s >= base else 0
    out = set()
    for a_in in (0, 1):
        a = a_in; e = [0] * K
        for i in range(K):
            s = w[i] + a; e[i] = s % base; a = 1 if s >= base else 0
        if not B["AOK"][t][jE][a]:
            continue
        ev0 = B["EV0"][t][jE][a]
        if not do_shift:
            if g == 0:
                if ev0 + B["RV"][t][jE] != B["V"][tn][jE]:
                    continue
                nw = [e[i] + r[i] for i in range(K)]
                out.add(tuple(nw[::-1]))
            else:
                if ev0 + r[K - 1] != B["V"][tn][jE]:
                    continue
                for rin in range(base):
                    nw = [e[0] + rin] + [e[i] + r[i - 1] for i in range(1, K)]
                    out.add(tuple(nw[::-1]))
        else:
            if g == 0:
                nw = [e[i + 1] + r[i + 1] for i in range(K - 1)] + [ev0 + B["RV"][t][jE]]
                out.add(tuple(nw[::-1]))
            else:
                nw = [e[i + 1] + r[i] for i in range(K - 1)] + [ev0 + r[K - 1]]
                out.add(tuple(nw[::-1]))
    return out


def tarjan_scc(nodes, adj):
    idx = {}; low = {}; on = set(); st = []; comps = []; cnt = 0
    for root in nodes:
        if root in idx:
            continue
        idx[root] = low[root] = cnt; cnt += 1
        st.append(root); on.add(root)
        work = [(root, 0, adj[root])]
        while work:
            u, i, nb = work[-1]
            if i < len(nb):
                work[-1] = (u, i + 1, nb)
                v = nb[i][0]
                if v not in idx:
                    idx[v] = low[v] = cnt; cnt += 1
                    st.append(v); on.add(v)
                    work.append((v, 0, adj[v]))
                elif v in on:
                    if idx[v] < low[u]:
                        low[u] = idx[v]
            else:
                work.pop()
                if work:
                    p = work[-1][0]
                    if low[u] < low[p]:
                        low[p] = low[u]
                if low[u] == idx[u]:
                    comp = []
                    while True:
                        x = st.pop(); on.discard(x); comp.append(x)
                        if x == u:
                            break
                    comps.append(comp)
    return comps


def run_py(base, clk_str, row0, mode, Bud, Kmax, fixed_jE=0):
    B = make_band_table(base, clk_str, row0)
    T, sV, BS = B["T"], B["sV"], 2 * base - 1
    allowShift = mode != "stat"
    reqW0 = mode == "strict_shift"
    phases = (
        [(t, jE, beta) for t in range(T) for jE in range(sV) for beta in range(Bud)]
        if allowShift
        else [(t, fixed_jE, 0) for t in range(T)]
    )
    prev = {ph: {()} for ph in phases}
    out_counts = []
    for K in range(1, Kmax + 1):
        nodes = [(ph, u + (v,)) for ph in phases for u in prev[ph] for v in range(BS)]
        node_set = set(nodes)
        adj = {nd: [] for nd in nodes}
        for (ph, u) in nodes:
            t, jE, beta = ph
            tn = (t + 1) % T
            ph_stay = (tn, jE, max(beta - 1, 0)) if allowShift else (tn, fixed_jE, 0)
            et_stay = 2 if (allowShift and beta == 0) else 0
            for nu in py_top_succ(B, t, jE, u, do_shift=False):
                dst = (ph_stay, nu)
                if dst in node_set:
                    adj[(ph, u)].append((dst, et_stay))
            if allowShift and beta == 0:
                ph_sh = (tn, (jE + 1) % sV, Bud - 1)
                for nu in py_top_succ(B, t, jE, u, do_shift=True):
                    dst = (ph_sh, nu)
                    if dst in node_set:
                        adj[(ph, u)].append((dst, 1))
        comps = tarjan_scc(nodes, adj)
        keep = {ph: set() for ph in phases}
        tot = 0
        for comp in comps:
            cset = set(comp)
            if not any(u[0] != B["V"][ph[0]][(ph[1] - 1) % sV] for (ph, u) in comp):
                continue
            hasEdge = len(comp) >= 2
            hasShift = False; hasW0 = False
            for nd in comp:
                for dst, et in adj[nd]:
                    if dst in cset:
                        hasEdge = True
                        if et == 1:
                            hasShift = True
                        if et == 2:
                            hasW0 = True
            ok = (hasShift and (not reqW0 or hasW0)) if allowShift else hasEdge
            if ok:
                for (ph, u) in comp:
                    keep[ph].add(u); tot += 1
        out_counts.append(tot)
        print(f"  PY K={K:2d} states={tot}")
        prev = keep
        if tot == 0:
            break
    return out_counts


def to_digits(n, base):
    d = []
    while n:
        d.append(n % base); n //= base
    return d


def from_digits(d, base):
    n = 0
    for x in reversed(d):
        n = n * base + x
    return n


def bigint_selftest(base, clk_str, row0, n_trials=20000, seed=42):
    B = make_band_table(base, clk_str, row0)
    rnd = random.Random(seed)
    tested_stay = tested_shift = bad = 0
    sV = B["sV"]
    for _ in range(n_trials):
        t = rnd.randrange(B["T"]); g_exp = B["clk"][t]; tn = (t + 1) % B["T"]
        K = rnd.randint(1, 5); lowc = rnd.randint(2, 6); wb = max(3 * sV + 3, 12)
        h = lowc + K + wb; par = rnd.randint(0, 1); nd = 2 * h - par; jE = rnd.randrange(sV)
        P = [rnd.randrange(2 * base - 1) for _ in range(lowc + K)]
        P += [B["V"][t][(jE + l) % sV] for l in range(wb)]
        if par == 1 and P[-1] % 2 == 1:
            P[-1] = (P[-1] + 1) % (2 * base - 1)
        d = [0] * nd
        for x in range(h):
            mi = nd - 1 - x
            if x == mi:
                d[x] = P[x] // 2
            else:
                lo = max(0, P[x] - (base - 1)); hi = min(P[x], base - 1)
                v = rnd.randint(lo, hi); d[x] = v; d[mi] = P[x] - v
        if d[-1] == 0:
            continue
        dm = to_digits(from_digits(d, base) + from_digits(d[::-1], base), base)
        if len(dm) - nd != g_exp:
            continue
        h2 = (len(dm) + 1) // 2
        P2 = [dm[x] + dm[len(dm) - 1 - x] for x in range(h2)]
        E = lowc + K
        u = tuple(P[E - 1 - q] for q in range(K))
        if all(P2[E + l] == B["V"][tn][(jE + l) % sV] for l in range(3 * sV)):
            tested_stay += 1
            if tuple(P2[E - 1 - q] for q in range(K)) not in py_top_succ(B, t, jE, u, do_shift=False):
                bad += 1; break
        if all(P2[E + l] == B["V"][tn][(jE + l) % sV] for l in range(1, 3 * sV + 1)):
            tested_shift += 1
            if tuple(P2[E - q] for q in range(K)) not in py_top_succ(B, t, jE, u, do_shift=True):
                bad += 1; break
    print(f"BIGINT TOP SELFTEST base={base} clk={clk_str} V={row0}: stay={tested_stay} shift={tested_shift} bad={bad}")
    assert bad == 0 and tested_stay > 50 and tested_shift > 50


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        bigint_selftest(9, "11000", [15, 15, 1, 1], 20000, 1)
        bigint_selftest(10, "1000", [11, 8, 5], 20000, 2)
        bigint_selftest(10, "10", [18, 9, 0], 20000, 3)
        sys.exit(0)
    base = int(sys.argv[1]); clk = sys.argv[2]
    row0 = [int(x) for x in sys.argv[3].split(",")]
    mode = sys.argv[4]; Bud = int(sys.argv[5]); Kmax = int(sys.argv[6])
    jE = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    print(f"PY {mode} base={base} clk={clk} V={row0} Bud={Bud} jE={jE}")
    run_py(base, clk, row0, mode, Bud, Kmax, jE)

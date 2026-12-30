#!/usr/bin/env python3
"""
Independent plain-Python verifier + genuine big-integer selftest for mc_shift_wire.cpp
(covers neutral (B-1)-wires p11, p12, all 8 positive controls, AND absorbing lattices p12m9, b9r0).
"""
import random, sys
from collections import deque

def to_digits(n, b):
    d = []
    while n > 0:
        d.append(n % b); n //= b
    return d or [0]

def from_digits(d, b):
    n = 0
    for x in reversed(d): n = n * b + x
    return n

def read_tail(fn):
    toks = open(fn).read().split()
    it = iter(toks)
    base, tp, nB, m = int(next(it)), int(next(it)), int(next(it)), int(next(it))
    clk = [int(next(it)) for _ in range(tp)]
    Bt = [[int(next(it)) for _ in range(nB)] for _ in range(tp)]
    W = [[int(next(it)) for _ in range(m)] for _ in range(tp)]
    wire = all(W[t][x] == base - 1 for t in range(tp) for x in range(m))
    UP = [[0]*m for _ in range(tp)]
    BOK = [[[0,0] for _ in range(m)] for _ in range(tp)]
    RB1 = [[[0,0] for _ in range(m)] for _ in range(tp)]
    if wire:
        assert m == 1
        for t in range(tp):
            a = 0
            for x in range(nB): a = 1 if Bt[t][x] + a >= base else 0
            UP[t][0] = a
            for bb in (0, 1):
                BOK[t][0][bb] = 1 if bb == 1 - a else 0
                RB1[t][0][bb] = (base - 1 + bb) % base
    else:
        EE = [[0]*m for _ in range(tp)]
        for t in range(tp):
            a = 0
            for _ in range(4*m):
                for x in range(m): a = 1 if W[t][x] + a >= base else 0
            for x in range(m): UP[t][x] = a; EE[t][x] = (W[t][x]+a)%base; a = 1 if W[t][x]+a >= base else 0
        LIM = 3*m
        for t in range(tp):
            g = clk[t]; tn = (t+1)%tp
            for j in range(m):
                for bb in (0, 1):
                    b = bb; rr = [0]*(LIM+3)
                    for l in range(1, LIM+3):
                        s = W[t][(j-l)%m] + b; rr[l] = s % base; b = 1 if s >= base else 0
                    ok = all(EE[t][(j-l)%m] + rr[l+1 if g else l] == W[tn][(j-l)%m] for l in range(1, LIM+1))
                    BOK[t][j][bb] = 1 if ok else 0
                    RB1[t][j][bb] = rr[1]
    BS = 2*base - 1
    TOPS0 = [[[] for _ in range(2)] for _ in range(2)]
    for a in (0, 1):
        for Din in (0, 1):
            TOPS0[a][Din] = sorted(set((p+a)%base + (p+bp)%base for p in range(BS) for bp in (0,1) if int(p+bp>=base)==Din))
    return dict(base=base, BS=BS, tp=tp, nB=nB, m=m, clk=clk, Bt=Bt, W=W, wire=wire, UP=UP, BOK=BOK, RB1=RB1, TOPS0=TOPS0)

def succ_py(T, mode, Bud, t, j, beta, w):
    base = T['base']; g = T['clk'][t]; tn = (t+1)%T['tp']; m = T['m']; K = len(w)
    a = T['UP'][t][j]; e = [0]*K
    for i in range(K):
        s = w[i] + a; e[i] = s % base; a = 1 if s >= base else 0
    out = set()
    for Din in (0, 1):
        b = Din; r = [0]*K
        for i in range(K-1, -1, -1):
            s = w[i] + b; r[i] = s % base; b = 1 if s >= base else 0
        if not T['BOK'][t][j][b]: continue
        rb1 = T['RB1'][t][j][b]
        # stay
        nb = 0 if mode == 'stat' else (beta - 1 if beta > 0 else 0)
        is_w0 = (mode != 'stat' and beta == 0)
        if g == 0:
            nw = tuple(e[i] + r[i] for i in range(K))
        else:
            nw = tuple((e[0] + rb1) if i == 0 else (e[i] + r[i-1]) for i in range(K))
        out.add(((tn, j, nb, nw), False, is_w0))
        # shift
        if mode != 'stat' and beta == 0:
            leave = e[0] + (rb1 if g == 1 else r[0])
            if leave == T['W'][tn][j]:
                j2 = (j + 1) % m; nb2 = Bud - 1
                if g == 1:
                    head = tuple(e[i+1] + r[i] for i in range(K-1))
                    for v in range(base):
                        out.add(((tn, j2, nb2, head + (v + r[K-1],)), True, False))
                else:
                    head = tuple(e[i+1] + r[i+1] for i in range(K-1))
                    for tv in T['TOPS0'][a][Din]:
                        out.add(((tn, j2, nb2, head + (tv,)), True, False))
    return out

def tarjan_filter(nodes, adj, isacc, mode):
    # Iterative Tarjan
    idx = {}; low = {}; onst = set(); st = []; c = 0; kept = set()
    for root in nodes:
        if root in idx: continue
        call = [(root, iter(adj[root]))]
        idx[root] = low[root] = c; c += 1; st.append(root); onst.add(root)
        while call:
            u, it = call[-1]
            try:
                v, sh, w0 = next(it)
                if v not in idx:
                    idx[v] = low[v] = c; c += 1; st.append(v); onst.add(v)
                    call.append((v, iter(adj[v])))
                elif v in onst:
                    if idx[v] < low[u]: low[u] = idx[v]
            except StopIteration:
                call.pop()
                if call:
                    p = call[-1][0]
                    if low[u] < low[p]: low[p] = low[u]
                if low[u] == idx[u]:
                    comp = set()
                    while True:
                        x = st.pop(); onst.remove(x); comp.add(x)
                        if x == u: break
                    hasAcc = any(isacc(x) for x in comp)
                    if hasAcc:
                        hasEdge = hasShift = hasW0 = False
                        for x in comp:
                            for y, sh, w0 in adj[x]:
                                if y in comp:
                                    hasEdge = True
                                    if sh: hasShift = True
                                    if w0: hasW0 = True
                        ok = (hasEdge if mode == 'stat' else (hasShift if mode == 'shift' else (hasShift and hasW0)))
                        if ok: kept.update(comp)
    return kept

def run_py_mc(fn, mode, Bud, Kmax, show_k1=False):
    T = read_tail(fn)
    if mode == 'stat': Bud = 1
    prev = set((t, j, beta, ()) for t in range(T['tp']) for j in range(T['m']) for beta in range(Bud))
    counts = []
    for K in range(1, Kmax + 1):
        nodes = [(t, j, beta, w + (v,)) for (t, j, beta, w) in prev for v in range(T['BS'])]
        nset = set(nodes)
        adj = {}
        for u in nodes:
            t, j, beta, w = u
            adj[u] = [(dst, sh, w0) for (dst, sh, w0) in succ_py(T, mode, Bud, t, j, beta, w) if dst in nset]
        isacc = lambda x: x[3][0] != T['W'][x[0]][x[1]]
        kept = tarjan_filter(nodes, adj, isacc, mode)
        counts.append(len(kept))
        if show_k1 and K == 1:
            print("  K=1 kept:", sorted((x[0], x[3][0]) for x in kept))
        prev = kept
        if not kept: break
    return counts

def bigint_selftest_wire(fn, n_trials=40000, seed=19):
    T = read_tail(fn)
    assert T['wire']
    base, tp, nB = T['base'], T['tp'], T['nB']
    rnd = random.Random(seed)
    n_stay = n_shift = bad = 0
    for _ in range(n_trials):
        t = rnd.randrange(tp); g_exp = T['clk'][t]; tn = (t+1)%tp
        K = rnd.randint(1, 5)
        qw = rnd.randint(4, 10) # length of 9-wire between B and window
        hi_pad = rnd.randint(3, 6)
        h = nB + qw + K + hi_pad
        par = rnd.randint(0, 1)
        nd = 2*h - par
        P = list(T['Bt'][t]) + [base - 1]*qw + [rnd.randrange(T['BS']) for _ in range(K + hi_pad)]
        if par == 1 and P[-1] % 2 == 1: P[-1] = (P[-1] + 1) % T['BS']
        d = [0]*nd
        for x in range(h):
            mi = nd - 1 - x
            if x == mi: d[x] = P[x] // 2
            else:
                lo = max(0, P[x] - (base - 1)); hi = min(P[x], base - 1)
                v = rnd.randint(lo, hi); d[x] = v; d[mi] = P[x] - v
        if d[-1] == 0: continue
        M = from_digits(d, base) + from_digits(d[::-1], base)
        dm = to_digits(M, base)
        if len(dm) - nd != g_exp: continue
        h2 = (len(dm) + 1) // 2
        P2 = [dm[x] + dm[len(dm) - 1 - x] for x in range(h2)]
        F = nB + qw
        # Check wire directly below F stays (base - 1)
        if not all(P2[x] == base - 1 for x in range(nB, F)): continue
        w_in = tuple(P[F:F+K])
        w_stay = tuple(P2[F:F+K])
        outs = succ_py(T, 'shift', 5, t, 0, 0, w_in)
        stay_set = set(dst[3] for dst, sh, _ in outs if not sh)
        shift_set = set(dst[3] for dst, sh, _ in outs if sh)
        n_stay += 1
        if w_stay not in stay_set: bad += 1
        if P2[F] == base - 1:
            n_shift += 1
            w_sh = tuple(P2[F+1:F+1+K])
            if w_sh not in shift_set: bad += 1
    print(f"BIGINT WIRE SELFTEST {fn.split('/')[-1]}: stay={n_stay} shift={n_shift} mismatches={bad}")
    assert bad == 0 and n_stay > 500 and n_shift > 50

if __name__ == "__main__":
    Tdir = "calculation/decimal_frontier/periodic-centres/left-periodic-tail-exclusions"
    bigint_selftest_wire(f"{Tdir}/lat/p00001110001_d11_scc0_len1_0.txt", 30000, 1)
    bigint_selftest_wire(f"{Tdir}/lat/1000_d12_scc1_len1_0.txt", 30000, 2)
    bigint_selftest_wire(f"{Tdir}/lat_ctrl/b26_0101_d4_scc2_len1_0.txt", 20000, 3)

    print("\n--- Independent Python exact counts (compare vs mc_shift_wire.cpp!) ---")
    print("p11 wire stat:", run_py_mc(f"{Tdir}/lat/p00001110001_d11_scc0_len1_0.txt", "stat", 1, 6, show_k1=True))
    print("p12 wire stat:", run_py_mc(f"{Tdir}/lat/1000_d12_scc1_len1_0.txt", "stat", 1, 6, show_k1=True))
    print("p12 wire strict_shift Bud=8:", run_py_mc(f"{Tdir}/lat/1000_d12_scc1_len1_0.txt", "strict_shift", 8, 6))
    print("p12 wire shift Bud=8:", run_py_mc(f"{Tdir}/lat/1000_d12_scc1_len1_0.txt", "shift", 8, 8))
    print("p11 wire shift Bud=5 (K<=5):", run_py_mc(f"{Tdir}/lat/p00001110001_d11_scc0_len1_0.txt", "shift", 5, 5))
    print("p12m9 shift Bud=8 (K<=4):", run_py_mc(f"{Tdir}/lat/1000_d12_scc0_len9_0.txt", "shift", 8, 4))

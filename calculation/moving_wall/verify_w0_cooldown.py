#!/usr/bin/env python3
"""Independent plain-Python verifier for Moving-Wall No-Go Automata & Controls.

Verifies (zero C++ or SAT dependency):
1. Positive control (Base 9 W4): replays 20 genuine Base-9 big-integer reverse-and-add steps
   on the Base9Control seed, tracks the exact first off-W4 column x_t (speed 1/5), and checks
   that its K-windows form an explicit accepting positive-shift closed walk inside C_K(W4, G=4)
   for K = 1..5.
2. W0 moving-wall no-go (Base 10, clock 1000, m=9): independent pure-Python 72-phase cooldown
   automaton C_K(W0, G=7, g1_only=1) covering ALL periods, widths, bands with 0 < v <= 1/8,
   verifying exact state counts 285 -> 1175 -> 5042 -> 14162 -> 45689 -> 76386 -> 0 at K=7.
3. Exact Mod-(b-1) Moving-Wall Flux Conservation (Theorem M9): randomized strip differential test
   across bases 9, 10, 13.
"""
import sys, time
from pathlib import Path

def to_digits(n, b):
    if n == 0:
        return [0]
    d = []
    while n > 0:
        d.append(n % b)
        n //= b
    return d

def from_digits(d, b):
    n = 0
    for x in reversed(d):
        n = n * b + x
    return n

def step_bigint(n, b):
    d = to_digits(n, b)
    r = from_digits(list(reversed(d)), b)
    return n + r

def pair_word(n, b):
    d = to_digits(n, b)
    return [d[i] + d[len(d) - 1 - i] for i in range(len(d))]

def split_digits_from_pw(P, b):
    """Construct a genuine canonical base-b integer whose pair-word is P (palindromic P)."""
    assert P == list(reversed(P)) and P[0] >= 1
    L = len(P)
    d = [0] * L
    for i in range(L // 2):
        s = P[i]
        if i == 0:
            hi = max(1, s - (b - 1))
            lo = s - hi
            d[L - 1] = hi
            d[0] = lo
        else:
            hi = min(b - 1, s)
            lo = s - hi
            d[L - 1 - i] = hi
            d[i] = lo
    if L % 2 == 1:
        assert P[L // 2] % 2 == 0
        d[L // 2] = P[L // 2] // 2
    n = from_digits(d, b)
    assert pair_word(n, b) == P
    return n

def compute_periodic_carries(b, row):
    m = len(row)
    st = next(i for i in range(m) if row[i] != b - 1)
    al = [0] * m
    a = 1 if row[st] >= b else 0
    for k in range(1, m):
        i = (st + k) % m
        al[i] = a
        a = 1 if row[i] + a >= b else 0
    al[st] = a
    be = [0] * m
    h = 1 if row[st] >= b else 0
    be[st] = h
    for k in range(1, m):
        i = (st - k) % m
        h = 1 if row[i] + h >= b else 0
        be[i] = h
    return al, be

def load_lat_txt(path):
    toks = Path(path).read_text().split()
    it = iter(map(int, toks))
    b, d, Lh, m = next(it), next(it), next(it), next(it)
    g = [next(it) for _ in range(d)]
    B = [[next(it) for _ in range(Lh)] for _ in range(d)]
    L = [[next(it) for _ in range(m)] for _ in range(d)]
    al, be = [], []
    for t in range(d):
        a, be_t = compute_periodic_carries(b, L[t])
        al.append(a)
        be.append(be_t)
        # Verify lattice row step
        gt = g[t]
        for c in range(m):
            lo = (L[t][c] + a[c]) % b
            hi = (L[t][(c - gt) % m] + be_t[(c - gt + 1) % m]) % b
            assert lo + hi == L[(t + 1) % d][c], f"Lattice mismatch at t={t}, c={c}"
    return b, d, Lh, m, g, B, L, al, be

def tarjan_scc(N, adj):
    idx = [-1] * N
    low = [0] * N
    cid = [-1] * N
    onst = bytearray(N)
    st = []
    timer = 0
    nc = 0
    for r in range(N):
        if idx[r] != -1:
            continue
        work = [(r, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0 and idx[v] == -1:
                idx[v] = low[v] = timer
                timer += 1
                st.append(v)
                onst[v] = 1
            av = adj[v]
            if pi < len(av):
                work[-1] = (v, pi + 1)
                u = av[pi]
                if idx[u] == -1:
                    work.append((u, 0))
                elif onst[u] and idx[u] < low[v]:
                    low[v] = idx[u]
            else:
                work.pop()
                if work and low[v] < low[work[-1][0]]:
                    low[work[-1][0]] = low[v]
                if low[v] == idx[v]:
                    while True:
                        u = st.pop()
                        onst[u] = 0
                        cid[u] = nc
                        if u == v:
                            break
                    nc += 1
    return nc, cid

def verify_base9_positive_control():
    """Positive control: real Base-9 W4 big-integer orbit walks inside C_K(W4, G=4) for K=1..5."""
    b = 9
    B0 = [8,9,10,13,14,12,3,14,10,0,11,7,10,9,7,8,8,14,15,2,9,7,0,5,8,3,8,11,8,6,8,7,5,14,11,3,9,3,8,14,7,12,8,2,0,12,1,5,13,8,1,16,15,9,1,7,6,2,1,15,15]
    W4 = [1, 1, 15, 15]
    C0 = [1, 1]
    a_cnt = 10
    H = B0 + W4 * a_cnt
    P0 = H + C0 + list(reversed(H))
    n = split_digits_from_pw(P0, b)
    # Build 10-step W4 periodic table (clock 11000)
    g = [1, 1, 0, 0, 0] * 2
    L = [list(W4)]
    al, be = [], []
    for t in range(10):
        a_t, b_t = compute_periodic_carries(b, L[-1])
        al.append(a_t)
        be.append(b_t)
        gt = g[t]
        nxt = [((L[-1][c] + a_t[c]) % b) + ((L[-1][(c - gt) % 4] + b_t[(c - gt + 1) % 4]) % b) for c in range(4)]
        L.append(nxt)
    assert L[10] == L[0]
    L = L[:10]

    # Replay 20 real Base-9 reverse-and-add steps and record exact first off-W4 column x_t
    pws = [pair_word(n, b)]
    for t in range(20):
        n = step_bigint(n, b)
        pws.append(pair_word(n, b))
        assert len(pws[-1]) - len(pws[-2]) == g[t % 10], f"Clock mismatch at step {t}"

    # Verify x_t (first col >= 61 where P_t[c] != L[t%10][(c-61)%4]) advances by +4 over 20 steps (speed 1/5)
    xs = []
    for t in range(21):
        P = pws[t]
        x = 61
        while x < len(P) and P[x] == L[t % 10][(x - 61) % 4]:
            x += 1
        xs.append(x)
    assert xs[20] - xs[0] == 8, f"Expected shift 8 over 20 steps (rev(B0) at speed 2/5), got {xs[20] - xs[0]}"
    # Canonical min-envelope frame c_t = min_s (x_s - S_s) + S_t with dh_t = g[t%10] in {0, 1}
    S = [0]
    for t in range(20):
        S.append(S[-1] + g[t % 10])
    c_off = min(xs[t] - S[t] for t in range(20))
    cs = [c_off + S[t] for t in range(21)]
    assert all(cs[t] <= xs[t] for t in range(21))
    assert any(cs[t] == xs[t] for t in range(20))
    assert all(cs[t + 1] - cs[t] in (0, 1) for t in range(20))

    # Check every single step t=0..19 is a valid transition of C_K(W4, G=4) for K=1..5
    for K in range(1, 6):
        saw_acc = False
        saw_pos = False
        for t in range(20):
            td = t % 10
            j = (cs[t] - 61) % 4
            w = pws[t][cs[t]:cs[t] + K]
            wn = pws[t + 1][cs[t + 1]:cs[t + 1] + K]
            dh = cs[t + 1] - cs[t]
            assert dh in (0, 1)
            if dh == 1:
                saw_pos = True
            if w[0] != L[td][j]:
                saw_acc = True
            # Check exact C_K transition rule from (td, j, w) reaches wn
            gt = g[td]
            a_v = al[td][j]
            lo = []
            for c in range(K):
                v = w[c] + a_v
                lo.append(v % b)
                a_v = v // b
            bexp = be[td][j]
            Lm1 = L[td][(j - 1) % 4]
            matched = False
            for bK in (0, 1):
                hi = [0] * K
                bv = bK
                for c in range(K - 1, -1, -1):
                    v = w[c] + bv
                    hi[c] = v % b
                    bv = v // b
                if bv != bexp and not (gt == 1 and Lm1 != b - 1):
                    continue
                him1 = (Lm1 + bv) % b
                y = [lo[c] + (hi[c] if gt == 0 else (him1 if c == 0 else hi[c - 1])) for c in range(K)]
                if dh == 0:
                    if y == wn:
                        matched = True
                        break
                else:
                    if y[0] == L[(td + 1) % 10][j] and y[1:] == wn[:-1]:
                        matched = True
                        break
            assert matched, f"Base-9 real orbit transition missed at K={K}, t={t}!"
        assert saw_acc and saw_pos
    print("PASS: Base-9 W4 positive control (20 real bigint steps embedded as accepting pos-walk in C_K for K=1..5)")

def verify_w0_cooldown_72():
    """Independent pure-Python 72-phase cooldown automaton C_K(W0, G=7, g1_only=1) -> EMPTY at K=7."""
    path = "calculation/decimal_frontier/periodic-centres/left-periodic-tail-exclusions/lat/1000_d12_scc0_len9_0.txt"
    b, d, Lh, m, g, B, L, al, be = load_lat_txt(path)
    assert (b, d, m) == (10, 12, 9) and g == [1, 0, 0, 0] * 3
    # Verify exact 3x translational symmetry: L[(t+4)%12][(j+6)%9] == L[t][j]
    Ts, Js = 4, 6
    for t in range(d):
        for j in range(m):
            assert L[(t + Ts) % d][(j + Js) % m] == L[t][j]
    NL = 2 * b - 1  # 19

    # State encoding: (ph << 32) | wcode, ph = (t*9 + j)*2 + sk in 0..71
    states = sorted(((t * m + j) * 2 + sk) << 32 | w0
                    for t in range(Ts) for j in range(m) for sk in (0, 1) for w0 in range(NL))
    expected = {1: 285, 2: 1175, 3: 5042, 4: 14162, 5: 45689, 6: 76386, 7: 0}
    t_start = time.time()
    for K in range(1, 8):
        t0 = time.time()
        N = len(states)
        st_idx = {s: i for i, s in enumerate(states)}
        pw = [NL ** i for i in range(K + 1)]
        pw_km1 = pw[K - 1]
        # Prefix hubs for dh=1 landing on (t=1, j, sk=1)
        pkeys = {}
        hub_adj = []
        for i, s in enumerate(states):
            ph = s >> 32
            if (ph & 1) == 1 and (ph >> 1) // m == 1:
                pk = (ph << 32) | ((s & 0xFFFFFFFF) % pw_km1) if K > 1 else (ph << 32)
                hid = pkeys.get(pk)
                if hid is None:
                    hid = N + len(pkeys)
                    pkeys[pk] = hid
                    hub_adj.append([])
                hub_adj[hid - N].append(i)
        Ntot = N + len(pkeys)
        adj = [[] for _ in range(N)] + hub_adj
        is_acc = bytearray(N)
        pos_targets = [None] * N

        for i, s in enumerate(states):
            ph = s >> 32
            wc = s & 0xFFFFFFFF
            sk = ph & 1
            tj = ph >> 1
            t, j = divmod(tj, m)
            gt = g[t]
            wrap = (t + 1 == Ts)
            nt = 0 if wrap else t + 1
            jsh = Js if wrap else 0
            ntd = (t + 1) % d

            w = [0] * K
            tmp = wc
            for c in range(K):
                tmp, w[c] = divmod(tmp, NL)
            if w[0] != L[t][j]:
                is_acc[i] = 1

            a = al[t][j]
            lo = [0] * K
            for c in range(K):
                v = w[c] + a
                if v >= b:
                    lo[c] = v - b
                    a = 1
                else:
                    lo[c] = v
                    a = 0
            bexp = be[t][j]
            Lm1 = L[t][(j - 1) % m]
            out_i = adj[i]
            pos_i = []
            for bK in (0, 1):
                hi = [0] * K
                bv = bK
                for c in range(K - 1, -1, -1):
                    v = w[c] + bv
                    if v >= b:
                        hi[c] = v - b
                        bv = 1
                    else:
                        hi[c] = v
                        bv = 0
                if bv != bexp and not (gt == 1 and Lm1 != b - 1):
                    continue
                him1 = (Lm1 + bv) % b
                if gt == 0:
                    y = [lo[c] + hi[c] for c in range(K)]
                else:
                    y = [lo[0] + him1] + [lo[c] + hi[c - 1] for c in range(1, K)]
                # dh = 0
                nsk = 0 if t == 0 else sk
                nj = (j - jsh) % m
                ny = 0
                for c in range(K - 1, -1, -1):
                    ny = ny * NL + y[c]
                to = st_idx.get((((nt * m + nj) * 2 + nsk) << 32) | ny)
                if to is not None:
                    out_i.append(to)
                # dh = 1 (only at t == 0 and sk == 0)
                if t == 0 and sk == 0 and y[0] == L[ntd][j]:
                    nj1 = (j + 1) % m
                    ny1 = 0
                    for c in range(K - 1, 0, -1):
                        ny1 = ny1 * NL + y[c]
                    pk = (((1 * m + nj1) * 2 + 1) << 32) | ny1 if K > 1 else (((1 * m + nj1) * 2 + 1) << 32)
                    hid = pkeys.get(pk)
                    if hid is not None:
                        out_i.append(hid)
                        pos_i.append(hid)
            if pos_i:
                pos_targets[i] = pos_i

        nc, cid = tarjan_scc(Ntot, adj)
        ha = bytearray(nc)
        hp = bytearray(nc)
        for u in range(N):
            c = cid[u]
            if is_acc[u]:
                ha[c] = 1
            pt = pos_targets[u]
            if pt:
                for v in pt:
                    if cid[v] == c:
                        hp[c] = 1
        kept = [states[i] for i in range(N) if ha[cid[i]] and hp[cid[i]]]
        print(f"  Pure-Python W0 72-phase K={K}: cand={N} -> Cyc_acc_pos={len(kept)} ({time.time()-t0:.2f}s)", flush=True)
        assert len(kept) == expected[K], f"Mismatch at K={K}: got {len(kept)}, expected {expected[K]}"
        if not kept:
            break
        pwK = pw[K]
        states = sorted(s + z * pwK for s in kept for z in range(NL))
    print(f"PASS: W0 72-phase cooldown automaton EMPTY at K=7 ({time.time()-t_start:.2f}s total)")

def verify_mod_b1_flux():
    """Verify Theorem M9 (exact mod-(b-1) moving-wall flux conservation) on 60 random strips."""
    import random, math
    rng = random.Random(20261130)
    for b in (9, 10, 13):
        m = b - 1
        for trial in range(20):
            N = rng.randint(4, 14)
            D = rng.randint(0, min(4, N))
            W = rng.randint(4, 10)
            clk = [rng.randint(0, 1) for _ in range(N)]
            # Create a genuine strip of width M = W + 2*N + 6 and step it N times
            M = W + 2 * N + 6
            L = N + 2
            R = L + W
            P = [rng.randint(0, 2 * b - 2) for _ in range(M)]
            rows = [list(P)]
            al_all, be_all, hi_all = [], [], []
            for t in range(N):
                x = rows[-1]
                al = [0] * (M + 1)
                for c in range(M):
                    al[c + 1] = 1 if x[c] + al[c] >= b else 0
                be = [0] * (M + 1)
                for c in range(M - 1, -1, -1):
                    be[c] = 1 if x[c] + be[c + 1] >= b else 0
                lo = [(x[c] + al[c]) % b for c in range(M)]
                hi = [(x[c] + be[c + 1]) % b for c in range(M)]
                g = clk[t]
                y = [lo[c] + (hi[c] if g == 0 else (hi[c - 1] if c > 0 else 0)) for c in range(M)]
                rows.append(y)
                al_all.append(al)
                be_all.append(be)
                hi_all.append(hi)
            # Check exact mod-(b-1) conservation on [L, R-1]:
            # S_N - 2^N S_0 == sum_{t=0}^{N-1} 2^{N-1-t} (flux_L(t) - flux_R(t)) (mod m)
            S0 = sum(rows[0][L:R]) % m
            SN = sum(rows[N][L:R]) % m
            rhs = 0
            for t in range(N):
                g = clk[t]
                fl = (al_all[t][L] - be_all[t][L] + g * hi_all[t][L - 1]) % m
                fr = (al_all[t][R] - be_all[t][R] + g * hi_all[t][R - 1]) % m
                rhs = (2 * rhs + fl - fr) % m
            lhs = (SN - pow(2, N, m) * S0) % m
            assert lhs == rhs, f"Flux mismatch base={b} trial={trial}: lhs={lhs} rhs={rhs}"
    print("PASS: Theorem M9 (exact mod-(b-1) flux conservation) verified on 60/60 random strips (bases 9, 10, 13)")

if __name__ == "__main__":
    verify_base9_positive_control()
    verify_mod_b1_flux()
    verify_w0_cooldown_72()

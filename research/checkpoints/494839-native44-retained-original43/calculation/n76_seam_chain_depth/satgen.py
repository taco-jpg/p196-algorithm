"""CNF encoding of the N76 seam-chain problem for seam width w (base 10, original phases t = 0, 1, ...).

Unknowns: seams Q_t in [0..18]^w.  The CNF says that for every t < T the original local edge
(`mwedgeOK 10 (localEdge t Q_t Q_{t+1})`, mirrored by mw.edge_ok) is accepted.  By the Lean theorem
N76DeterministicSuccessor that is: the seam guards hold and Q_{t+1} = nextSeam t Q_t, which is a splice of
the normalised word nextJ against the next phase's background; that splice is what is encoded (carries are
single bits, digit sums are table lookups).  closed=True identifies Q_T with Q_0 (T = 76 is the cycle of
N76CycleLift); closed=False is the open chain Q_0 .. Q_T.  Every model must be re-checked with mw.edge_ok.

    python3 satgen.py W T [open]        # prints SAT/UNSAT; needs python-sat (pip install python-sat)
"""
import sys, itertools
from mw import *


def bg_given(p, eJ, eJb):
    """background quantities as functions of the seam's two exit carries (eJ, eJb)."""
    B, U, V, C = p['B'], p['U'], p['V'], p['C']
    DB, eB = norm(B, 0)
    XU1, cU = norm(U, eB)
    YU, _ = norm(U, cU)
    XV1, cV = norm(V, eJ)
    YV, _ = norm(V, cV)
    DC, eC = norm(C, cV)
    Vr = V[::-1]
    XVb1, cVb = norm(Vr, eC)
    YVb, _ = norm(Vr, cVb)
    Ur = U[::-1]
    XUb1, cUb = norm(Ur, eJb)
    YUb, _ = norm(Ur, cUb)
    DBb, gam = norm(B[::-1], cUb)
    return dict(cU=cU, YU=YU, XV1=XV1, cVb=cVb, YVb=YVb, XUb1=XUb1, YUb=YUb, gam=gam, cV=cV)


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, cl):
        self.clauses.append(list(cl))

    def onehot(self, n):
        vs = [self.new() for _ in range(n)]
        self.add(vs)
        for i in range(n):
            for j in range(i + 1, n):
                self.add([-vs[i], -vs[j]])
        return vs


def const_src(c):
    return [(c, None)]


def build(w, T=76, verbose=True, closed=True):
    cnf = CNF()
    Qv = []
    for t in range(T + (0 if closed else 1)):
        Qv.append([cnf.onehot(19) for _ in range(w)])
    Qlit = (lambda t, i: Qv[t % T][i]) if closed else (lambda t, i: Qv[t][i])
    # check structural constants
    info = []
    for t in range(T):
        p, q, r = pieces(t), pieces(t + 1), trims(t)
        n = len(p['left']) + w + len(p['right'])
        tabs = {(a, b): bg_given(p, a, b) for a in (0, 1) for b in (0, 1)}
        # gam and cU must be constant; cVb may depend on eJ only
        gams = {tabs[k]['gam'] for k in tabs}
        cUs = {tabs[k]['cU'] for k in tabs}
        assert len(gams) == 1 and len(cUs) == 1, ('gam/cU not constant', t)
        g = gams.pop(); cU = cUs.pop()
        cVb_by_eJ = {a: {tabs[(a, b)]['cVb'] for b in (0, 1)} for a in (0, 1)}
        assert all(len(v) == 1 for v in cVb_by_eJ.values())
        cVb_by_eJ = {a: next(iter(v)) for a, v in cVb_by_eJ.items()}
        info.append((p, q, r, n, g, cU, cVb_by_eJ, tabs))
    stats = dict(vars=0, clauses=0)
    for t in range(T):
        p, q, r, n, g, cU, cVb_by_eJ, tabs = info[t]
        left, right = p['left'], p['right']
        # ---- J cell sources: list of source descriptors (value,lit) lists
        J = []
        for c in left:
            J.append(const_src(c))
        for i in range(w):
            J.append([(v, Qlit(t, i)[v]) for v in range(19)])
        for c in right:
            J.append(const_src(c))
        assert len(J) == n
        # ---- low chain
        # carry represented as (kind,..): either const int or literal var (true => 1)
        def chain(cells, inlet):
            """cells: list of sources [(value, lit|None)]; inlet: ('const',0/1) or ('lit',var).
            returns (digit sources, outgoing carry as ('lit',var))"""
            digs = []
            k = inlet
            for src in cells:
                dvars = cnf.onehot(10)
                cn = cnf.new()  # carry-out var (true => 1)
                for (v, lv) in src:
                    for kin in (0, 1):
                        lits = []
                        if lv is not None:
                            lits.append(-lv)
                        if k[0] == 'lit':
                            lits.append(-k[1] if kin == 1 else k[1])
                        elif k[1] != kin:
                            continue
                        sm_ = v + kin
                        cnf.add(lits + [dvars[sm_ % 10]])
                        cnf.add(lits + [cn if sm_ // 10 == 1 else -cn])
                digs.append([(d, dvars[d]) for d in range(10)])
                k = ('lit', cn)
            return digs, k
        lowd, eJ_c = chain(J, ('const', cU))
        eJ = eJ_c[1]  # literal var: true => eJ=1
        # high inlet: depends on eJ
        # build the high chain inlet as literal-or-const
        if cVb_by_eJ[0] == cVb_by_eJ[1]:
            hin = ('const', cVb_by_eJ[0])
        else:
            assert cVb_by_eJ[0] == 0 and cVb_by_eJ[1] == 1
            hin = ('lit', eJ)
        highd, eJb_c = chain(J[::-1], hin)
        eJb = eJb_c[1]
        # ---- background sources that depend on exit carries
        def bit_src(vals0_vals1, bitlit):
            """const-valued source selected by a bit literal"""
            (a0, a1) = vals0_vals1
            if a0 == a1:
                return const_src(a0)
            return [(a0, -bitlit), (a1, bitlit)]
        # XV1 depends on eJ (carry into V), XUb1 on eJb, YVb on cVb(eJ)-> but cVb depends on eJ only
        XV1 = []
        for j in range(3):
            XV1.append(bit_src((tabs[(0, 0)]['XV1'][j], tabs[(1, 0)]['XV1'][j]), eJ))
        # also check independence from eJb
        for j in range(3):
            assert tabs[(0, 0)]['XV1'][j] == tabs[(0, 1)]['XV1'][j] and tabs[(1, 0)]['XV1'][j] == tabs[(1, 1)]['XV1'][j]
        XUb1 = []
        for j in range(20):
            XUb1.append(bit_src((tabs[(0, 0)]['XUb1'][j], tabs[(0, 1)]['XUb1'][j]), eJb))
            assert tabs[(0, 0)]['XUb1'][j] == tabs[(1, 0)]['XUb1'][j] and tabs[(0, 1)]['XUb1'][j] == tabs[(1, 1)]['XUb1'][j]
        YU = [const_src(c) for c in tabs[(0, 0)]['YU']]
        YUb = [const_src(c) for c in tabs[(0, 0)]['YUb']]
        # YUb depends on cUb which depends on eJb: check constant
        for a in (0, 1):
            for b2 in (0, 1):
                assert tabs[(a, b2)]['YUb'] == tabs[(0, 0)]['YUb']
        YVb_by = {a: tabs[(a, 0)]['YVb'] for a in (0, 1)}
        YVb = []
        for j in range(3):
            YVb.append(bit_src((YVb_by[0][j], YVb_by[1][j]), eJ))
        # low = YU ++ dL ++ XV1 ; high = rev(YUb[:g]) ++ rev(XUb1) ++ rev(dH) ++ rev(YVb[g:])
        low = YU + lowd + XV1
        high = [YUb[i] for i in range(g - 1, -1, -1)] + XUb1[::-1] + highd[::-1] + [YVb[i] for i in range(2, g - 1, -1)]
        assert len(low) == len(high) == n + 23, (len(low), len(high), n)
        pre = rp(q['U'], r['pJL']) + q['left']
        suf = q['right'] + rp(q['V'], r['pJR'])
        assert len(pre) + w + len(suf) == n + 23, (t, len(pre), w, len(suf), n)
        for idx in range(n + 23):
            s1, s2 = low[idx], high[idx]
            if idx < len(pre):
                target = ('const', pre[idx])
            elif idx < len(pre) + w:
                target = ('var', Qlit(t + 1, idx - len(pre)))
            else:
                target = ('const', suf[idx - len(pre) - w])
            for (a, l1) in s1:
                for (b2, l2) in s2:
                    lits = []
                    if l1 is not None: lits.append(-l1)
                    if l2 is not None: lits.append(-l2)
                    sm = a + b2
                    if target[0] == 'const':
                        if sm != target[1]:
                            cnf.add(lits)
                    else:
                        if sm > 18:
                            cnf.add(lits)
                        else:
                            cnf.add(lits + [target[1][sm]])
    if verbose:
        print('w=%d vars=%d clauses=%d' % (w, cnf.nv, len(cnf.clauses)), file=sys.stderr)
    return cnf, Qv


def decode(model, Qv):
    ms = set(l for l in model if l > 0)
    out = []
    for t in range(len(Qv)):
        row = []
        for i in range(len(Qv[t])):
            v = [x for x in range(19) if Qv[t][i][x] in ms]
            assert len(v) == 1
            row.append(v[0])
        out.append(row)
    return out


def verify_solution(Qs, T=76):
    """full Lean-semantics check of the first T edges: mwedgeOK for each t"""
    for t in range(T):
        E = make_edge(t, Qs[t % T], Qs[(t + 1) % T])
        if not edge_ok(E):
            return False, t
    return True, None


if __name__ == '__main__':
    from pysat.solvers import Cadical195
    import time
    w = int(sys.argv[1])
    T = int(sys.argv[2]) if len(sys.argv) > 2 else 76
    closed = (len(sys.argv) <= 3) or sys.argv[3] != 'open'
    cnf, Qv = build(w, T, closed=closed)
    s = Cadical195(bootstrap_with=cnf.clauses)
    t0 = time.time()
    res = s.solve()
    print('w', w, 'T', T, 'closed' if closed else 'open', 'SAT' if res else 'UNSAT', '%.1fs' % (time.time() - t0))
    if res:
        Qs = decode(s.get_model(), Qv)
        print(Qs[0])

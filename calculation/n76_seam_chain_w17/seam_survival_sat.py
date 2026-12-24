"""SAT encoding: does a width-w seam Q_0 survive d consecutive original N76 edges (phases t0..t0+d-1)?

  python3 seam_survival_sat.py W D            # SAT iff some Q_0 in {0..18}^W has accepted edges at phases 0..D-1
  python3 seam_survival_sat.py W D closure    # additionally require Q_D = Q_0

Survival means seamGuards t Q_t holds and Q_{t+1} = nextSeam t Q_t for t = 0..D-1 (Lean: accepted_iff_nextSeam).
Seam entries are one-hot in 0..18 (the bound that acceptance forces); forward/backward normalisation carries are
Boolean variables; the boundary words depend only on the two outgoing carries (lo, hi) and are enumerated.
Needs python-sat (pip install python-sat); solver CaDiCaL 1.5.3.  A SAT model is re-checked by n76_reference."""
import sys, os, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n76_reference import *
from pysat.solvers import Cadical153
from pysat.formula import IDPool

def build(w, d, closure=False, t0=0):
    """Return (clauses, pool, Q) where Q[t][j][v] is the var of (q_{t,j} == v), t=0..d."""
    pool = IDPool()
    cl = []
    Q = [[[pool.id(("q", t, j, v)) for v in range(19)] for j in range(w)] for t in range(d + 1)]
    def exactly_one(vs):
        cl.append(list(vs))
        for a, b in itertools.combinations(vs, 2):
            cl.append([-a, -b])
    for t in range(d + 1):
        for j in range(w):
            exactly_one(Q[t][j])
    for t in range(d):
        tm = t0 + t
        g = growth(tm); m = seamMove(tm)
        lowin = lowInlet(tm); highin = highInlet(tm, 0)
        # facts the encoding relies on (also asserted for all t < 456 by gen_tables.py)
        assert all(suffixOut(tm, lo) == targetSuffix(tm) for lo in (0, 1)), "suffix guard not vacuous at phase %d" % tm
        assert len(targetLeft(tm)) == m and len(targetRight(tm)) == 1 - m
        prefok = [prefixOut(tm, hi) == targetPrefix(tm) for hi in (0, 1)]
        TL = targetLeft(tm); TR = targetRight(tm)
        lowhead = [lowHead(tm, lo)[0] for lo in (0, 1)]
        highleft = [(highLeft(tm, hi)[0] if g == 1 else None) for hi in (0, 1)]
        highright = [(highRight(tm, lo)[0] if g == 0 else None) for lo in (0, 1)]
        # forward carries cF[i], i = 0..w  (cF[0] const)
        cF = [pool.id(("cF", t, i)) for i in range(w + 1)]
        cl.append([cF[0]] if lowin else [-cF[0]])
        # backward carries cB[j] for j = w-1..0 plus cB[-1] -> hi ; index shift: cB[j] carry INTO q[j] from the right
        cB = [pool.id(("cB", t, j)) for j in range(w + 1)]   # cB[w] = carry into q[w-1] (const); cB[j] = carry out of q[j] = into q[j-1]; hi = cB[0]
        # define: cBin[j] (carry into q[j]) = cB[j+1]; carry out of q[j] = cB[j]
        cl.append([cB[w]] if highin else [-cB[w]])
        for j in range(w):
            # forward: cF[j+1] <-> q[j]>=10 or (q[j]==9 and cF[j])
            ge10 = Q[t][j][10:]
            for v in ge10:
                cl.append([-v, cF[j + 1]])
            for v in Q[t][j][:9]:
                cl.append([-v, -cF[j + 1]])
            cl.append([-Q[t][j][9], -cF[j], cF[j + 1]])
            cl.append([-Q[t][j][9], cF[j], -cF[j + 1]])
            # backward: carry out of q[j] = cB[j]; carry in = cB[j+1]
            for v in ge10:
                cl.append([-v, cB[j]])
            for v in Q[t][j][:9]:
                cl.append([-v, -cB[j]])
            cl.append([-Q[t][j][9], -cB[j + 1], cB[j]])
            cl.append([-Q[t][j][9], cB[j + 1], -cB[j]])
        lo = cF[w]; hi = cB[0]
        # prefix guard
        for h in (0, 1):
            if not prefok[h]:
                cl.append([-hi] if h == 1 else [hi])
        # digit variables
        xd = [[pool.id(("x", t, i, v)) for v in range(10)] for i in range(w)]
        yd = [[pool.id(("y", t, i, v)) for v in range(10)] for i in range(w)]
        for i in range(w):
            exactly_one(xd[i]); exactly_one(yd[i])
            for u in range(19):
                for c in (0, 1):
                    # x[i] = (q[i] + cF[i]) % 10
                    lit_c = -cF[i] if c == 0 else cF[i]
                    cl.append([-Q[t][i][u], -lit_c, xd[i][(u + c) % 10]])
                    lit_b = -cB[i + 1] if c == 0 else cB[i + 1]
                    cl.append([-Q[t][i][u], -lit_b, yd[i][(u + c) % 10]])
        # middle window mid[i] = x_i + yy_i, i = 0..w ; z_j = mid[j+m]
        # represent mid[i] via one-hot variables only when needed (for z_j and end guards)
        def sum_clauses(xvars, xconst, yvars, yconst, zvars_or_const):
            """add clauses enforcing z = x + y where x,y are one-hot var lists (len10) or constants.
               zvars_or_const: ('var', onehot list len 19) or ('const', value)"""
            xs = [(a, xvars[a] if xvars else None) for a in (range(10) if xvars else [xconst])]
            ys = [(b, yvars[b] if yvars else None) for b in (range(10) if yvars else [yconst])]
            for a, xa in xs:
                for b, yb in ys:
                    lits = []
                    if xa is not None: lits.append(-xa)
                    if yb is not None: lits.append(-yb)
                    kind, z = zvars_or_const
                    if kind == "var":
                        cl.append(lits + [z[a + b]])
                    else:
                        if a + b != z:
                            cl.append(lits)   # forbid this combination
        for i in range(w + 1):
            # x side
            if i < w:
                xv, xc = xd[i], None
            else:
                xv, xc = None, None   # depends on lo: handle by cases below
            jj = i - g
            if 0 <= jj < w:
                yv, yc = yd[jj], None
            else:
                yv, yc = None, None
            # determine consumers of mid[i]
            consumers = []
            jz = i - m
            if 0 <= jz < w:
                consumers.append(("var", Q[t + 1][jz]))
            if m == 1 and i == 0:
                consumers.append(("const", TL[0]))
            if m == 0 and i == w:
                consumers.append(("const", TR[0]))
            for cons in consumers:
                if xv is not None and yv is not None:
                    sum_clauses(xv, None, yv, None, cons)
                else:
                    # at least one side depends on boundary constants that depend on lo/hi bit
                    # enumerate over the relevant carry bits (lo, hi)
                    for lov in (0, 1):
                        for hiv in (0, 1):
                            lo_lit = -lo if lov == 0 else lo
                            hi_lit = -hi if hiv == 0 else hi
                            if i < w:
                                xvv, xcc = xd[i], None
                                guard = []
                            else:
                                xvv, xcc = None, lowhead[lov]
                                guard = [lo_lit]
                            if 0 <= jj < w:
                                yvv, ycc = yd[jj], None
                            elif jj < 0:
                                yvv, ycc = None, highleft[hiv]
                                guard = guard + [hi_lit]
                            else:
                                yvv, ycc = None, highright[lov]
                                if lo_lit not in guard: guard = guard + [lo_lit]
                            # emit with guard literals (negated condition)
                            xs = list(range(10)) if xvv is not None else [xcc]
                            ys = list(range(10)) if yvv is not None else [ycc]
                            for a in xs:
                                for b in ys:
                                    lits = [-l for l in guard]
                                    if xvv is not None: lits.append(-xvv[a])
                                    if yvv is not None: lits.append(-yvv[b])
                                    kind, z = cons
                                    if kind == "var":
                                        cl.append(lits + [z[a + b]])
                                    else:
                                        if a + b != z:
                                            cl.append(lits)
                            # note: duplicates across (lov,hiv) combos that don't affect this cell are harmless
    if closure:
        for j in range(w):
            for v in range(19):
                cl.append([-Q[0][j][v], Q[d][j][v]])
                cl.append([Q[0][j][v], -Q[d][j][v]])
    return cl, pool, Q

def solve(w, d, closure=False, t0=0, verbose=True):
    t = time.time()
    cl, pool, Q = build(w, d, closure, t0)
    tb = time.time() - t
    S = Cadical153(bootstrap_with=cl)
    t = time.time()
    r = S.solve()
    ts = time.time() - t
    model = None
    if r:
        mset = set(l for l in S.get_model() if l > 0)
        model = [[[v for v in range(19) if Q[tt][j][v] in mset][0] for j in range(w)] for tt in range(d + 1)]
    S.delete()
    if verbose:
        print("w=%d d=%d closure=%s -> %s  (vars=%d clauses=%d build=%.1fs solve=%.1fs)" % (w, d, closure, "SAT" if r else "UNSAT", pool.top, len(cl), tb, ts), flush=True)
    return r, model

if __name__ == "__main__":
    w = int(sys.argv[1]); d = int(sys.argv[2])
    r, model = solve(w, d, closure=(len(sys.argv) > 3 and sys.argv[3] == "closure"))
    if r:
        # verify the model with the python reference
        ok = True
        for t in range(d):
            if not seamGuards(t, model[t]) or nextSeam(t, model[t]) != model[t + 1]:
                ok = False; print("MODEL FAILS reference at t=%d" % t, model[t], model[t+1])
                break
        print("model verified by reference:", ok)
        if len(sys.argv) <= 3:
            print("Q0 =", model[0])

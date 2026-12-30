"""CNF encoding of the N76 seam dynamics (width n, K steps), with optional cyclic closure."""
import sys, time
from cellspec import phase_tables

class Const:
    def __init__(self,v): self.v=v

class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []
    def var(self):
        self.nv += 1
        return self.nv
    def add(self, *lits):
        out=[]
        for l in lits:
            if l is True: return
            if l is False: continue
            out.append(l)
        self.cl.append(out)
    def onehot(self, k):
        vs = [self.var() for _ in range(k)]
        self.cl.append(vs[:])
        for i in range(k):
            for j in range(i + 1, k):
                self.cl.append([-vs[i], -vs[j]])
        return vs

def build(K=76, closure=True, width=18, phases=None, Ps=None):
    n = width
    C = CNF()
    Ps = Ps or [phase_tables(t) for t in range(76)]
    nrows = K if closure else K + 1
    Q = []
    for t in range(nrows):
        Q.append([C.onehot(19) for _ in range(n)])
    def Qrow(t):
        return Q[t % nrows] if closure else Q[t]
    C.marks = []
    for t in range(K):
        C.marks.append(len(C.cl))
        P = Ps[(t if phases is None else phases[t]) % 76]
        q = Qrow(t); qn = Qrow(t + 1)
        # carries
        f = [None] * (n + 1)      # f[j]: carry into position j from the left; python bool const or var
        f[0] = Const(P['lin'])
        for j in range(1, n + 1): f[j] = C.var()
        R = [None] * (n + 1)      # R[k]: carry into position k-1... R[j+1]=carry into j from right ; R[0]=hi
        R[n] = Const(P['hin'])
        for k in range(n): R[k] = C.var()
        d = [C.onehot(10) for _ in range(n)]
        e = [C.onehot(10) for _ in range(n)]
        def lit_is(bit, val):
            """literal meaning (bit == val); bit may be python int const -> returns True/False"""
            if isinstance(bit, Const):
                return bit.v == val
            return bit if val == 1 else -bit
        for j in range(n):
            for v in range(19):
                for fv in (0, 1):
                    s = v + fv
                    dig, co = s % 10, s // 10
                    # low chain: q[v] & f[j]==fv -> d[dig] & f[j+1]==co
                    l = lit_is(f[j], fv)
                    pre = [-q[j][v]]
                    if l is True: pass
                    elif l is False: continue
                    else: pre.append(-l)
                    C.add(*pre, d[j][dig])
                    lc = lit_is(f[j + 1], co)
                    C.add(*pre, lc)
                for rv in (0, 1):
                    s = v + rv
                    dig, co = s % 10, s // 10
                    l = lit_is(R[j + 1], rv)
                    pre = [-q[j][v]]
                    if l is True: pass
                    elif l is False: continue
                    else: pre.append(-l)
                    C.add(*pre, e[j][dig])
                    lc = lit_is(R[j], co)
                    C.add(*pre, lc)
        lo, hi = f[n], R[0]
        # guards on bits
        for bit, ok in ((lo, P['okLo']), (hi, P['okHi'])):
            if len(ok) == 0: C.add()
            elif len(ok) == 1: C.add(lit_is(bit, ok[0]))
        g, m = P['g'], P['m']
        LH, HR, HL = P['LH'], P['HR'], P['HL']
        # symbolic window entries: ('dig', var_list) or ('const', bitvar, {0:c0,1:c1})
        s1 = [('dig', d[j]) for j in range(n)] + [('const', lo, {0: LH[0][0], 1: LH[1][0]})]
        s2 = []
        if g == 1: s2.append(('const', hi, {0: HL[0][0], 1: HL[1][0]}))
        s2 += [('dig', e[j]) for j in range(n)]
        if g == 0: s2.append(('const', lo, {0: HR[0][0], 1: HR[1][0]}))
        assert len(s1) == n + 1 and len(s2) == n + 1
        for k in range(n + 1):
            a, b = s1[k], s2[k]
            if k < m: target = ('eq', P['tL'][k])
            elif k >= m + n: target = ('eq', P['tR'][k - m - n])
            else: target = ('q', qn[k - m])
            if a[0] == 'dig' and b[0] == 'dig':
                for x in range(10):
                    for y in range(10):
                        if target[0] == 'eq':
                            if x + y != target[1]: C.add(-a[1][x], -b[1][y])
                        else:
                            C.add(-a[1][x], -b[1][y], target[1][x + y])
                if target[0] == 'q':
                    # reverse direction propagation
                    for v in range(19):
                        for x in range(10):
                            y = v - x
                            if 0 <= y <= 9: C.add(-target[1][v], -a[1][x], b[1][y])
                            else: C.add(-target[1][v], -a[1][x])
                        for y in range(10):
                            x = v - y
                            if 0 <= x <= 9: C.add(-target[1][v], -b[1][y], a[1][x])
                            else: C.add(-target[1][v], -b[1][y])
            elif a[0] == 'dig' or b[0] == 'dig':
                dg, cs = (a, b) if a[0] == 'dig' else (b, a)
                bit, tab = cs[1], cs[2]
                for bv in (0, 1):
                    lb = lit_is(bit, bv)
                    if lb is False: continue
                    pre = [] if lb is True else [-lb]
                    c = tab[bv]
                    for x in range(10):
                        if target[0] == 'eq':
                            if x + c != target[1]: C.add(*pre, -dg[1][x])
                        else:
                            C.add(*pre, -dg[1][x], target[1][x + c])
                    if target[0] == 'q':
                        for v in range(19):
                            x = v - c
                            if 0 <= x <= 9: C.add(*pre, -target[1][v], dg[1][x])
                            else: C.add(*pre, -target[1][v])
            else:
                # const + const
                (b1, t1), (b2, t2) = (a[1], a[2]), (b[1], b[2])
                for v1 in (0, 1):
                    for v2 in (0, 1):
                        l1, l2 = lit_is(b1, v1), lit_is(b2, v2)
                        if l1 is False or l2 is False: continue
                        pre = []
                        if l1 is not True: pre.append(-l1)
                        if l2 is not True or (l2 is True): 
                            if l2 is not True: pre.append(-l2)
                        # if same bit var, combos with v1!=v2 contradictory -> skip
                        if (not isinstance(b1, Const) and not isinstance(b2, Const) and b1 == b2 and v1 != v2): continue
                        val = t1[v1] + t2[v2]
                        if target[0] == 'eq':
                            if val != target[1]: C.add(*pre)
                        else:
                            C.add(*pre, target[1][val])
    C.marks.append(len(C.cl))
    return C, Q

def decode(model_set, Q, t):
    return [next(v for v in range(19) if Q[t][j][v] in model_set) for j in range(len(Q[t]))]

if __name__ == '__main__':
    from pysat.solvers import Cadical195
    K = int(sys.argv[1]); closure = sys.argv[2] == '1'
    C, Q = build(K, closure)
    print('vars', C.nv, 'clauses', len(C.cl))
    t0 = time.time()
    s = Cadical195(bootstrap_with=C.cl)
    r = s.solve()
    print(K, closure, 'SAT' if r else 'UNSAT', round(time.time() - t0, 2), 's')
    if r:
        ms = set(x for x in s.get_model() if x > 0)
        Q0 = decode(ms, Q, 0)
        print('Q0', Q0)
        from n76_spec import seamGuards, nextSeam
        q = Q0; ok = True
        for t in range(K):
            if not seamGuards(t, q): print('GUARD FAIL', t); ok = False; break
            q = nextSeam(t, q)
        print('replay ok', ok, 'closed', (q == Q0) if closure else None)

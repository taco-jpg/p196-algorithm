"""SAT synthesis of a k-state DFA invariant for base-b reverse-and-add on folded words.

A DFA A (states 0..k-1, start 0, total transitions on regular letters 0..2b-2, acceptance table
f[q][z] for each end letter z) is a CERTIFICATE when
  (closure)   every valid folded word w in L(A) has F(w) in L(A);
  (safety)    for every valid w in L(A) the integer T(n) (n with fold(n)=w) is not a palindrome;
  (nonempty)  L(A) contains a valid word (first letter >= 1).
Then for any n0 with fold(n0) in L(A), all of T(n0), T^2(n0), ... are non-palindromes, so T(n0)
is a base-b Lychrel number.  Closure and safety are encoded by inductive over-approximations of
the reachable product configurations (sound: any model gives a genuine certificate, and every
model is re-checked exactly by check.py).  BFS-canonical symmetry breaking makes UNSAT at k mean:
no certificate DFA with exactly k reachable states.
"""
import sys, time, itertools
from pysat.formula import IDPool, CNF
from pysat.solvers import Solver
import folded as FD


class Enc:
    def __init__(self, b, k, sb=True, partial=True):
        self.b, self.k, self.partial = b, k, partial
        self.R = 2 * b - 1
        self.Z = FD.end_letters(b)
        self.S = [s for s in FD.states(b) if s != FD.INVALID]
        self.pool = IDPool()
        self.cl = []
        self.build(sb)

    def v(self, *key):
        return self.pool.id(key)

    def d(self, q, a, p): return self.v('d', q, a, p)
    def f(self, q, z): return self.v('f', q, z)
    def sink(self, q, a): return self.v('sink', q, a)

    def build(self, sb):
        b, k, R, Z, S = self.b, self.k, self.R, self.Z, self.S
        cl = self.cl
        # DFA: exactly one target per (q,a)
        for q in range(k):
            for a in range(R):
                lits = [self.d(q, a, p) for p in range(k)]
                if self.partial:
                    cl.append([self.sink(q, a)] + lits)
                    for l in lits:
                        cl.append([-self.sink(q, a), -l])
                else:
                    cl.append(lits)
                for i in range(k):
                    for j in range(i + 1, k):
                        cl.append([-lits[i], -lits[j]])
        # transducer tables
        trans = {}
        for s in S:
            for a in range(R):
                trans[(s, a)] = [(s2, o, eq) for (s2, o, eq) in FD.step(s, a, b) if s2 != FD.INVALID]
        fin = {}
        for s in S:
            for z in Z:
                fin[(s, z)] = [(t, eq) for (t, eq) in FD.finish(s, z, b) if t is not None]
        Rc = lambda q, q2, s: self.v('Rc', q, q2, s)
        X = lambda p, q2, s, a: self.v('X', p, q2, s, a)
        Rs = lambda q, s, pal: self.v('Rs', q, s, pal)
        Dead = lambda q, s: self.v('Dead', q, s)
        # ---- closure
        cl.append([Rc(0, 0, FD.INIT)])
        for s in S:
            for a in range(R):
                if not trans[(s, a)]:
                    continue
                for q in range(k):
                    for q2 in range(k):
                        for p in range(k):
                            cl.append([-Rc(q, q2, s), -self.d(q, a, p), X(p, q2, s, a)])
                for (s2, o, eq) in trans[(s, a)]:
                    for p in range(k):
                        for q2 in range(k):
                            for p2 in range(k):
                                cl.append([-X(p, q2, s, a), -self.d(q2, o, p2), Rc(p, p2, s2)])
                            if self.partial:
                                cl.append([-X(p, q2, s, a), -self.sink(q2, o), Dead(p, s2)])
        for s in S:
            for z in Z:
                for (t, eq) in fin[(s, z)]:
                    for q in range(k):
                        for q2 in range(k):
                            if len(t) == 1:
                                cl.append([-Rc(q, q2, s), -self.f(q, z), self.f(q2, t[0])])
                            else:
                                o, z2 = t
                                for p2 in range(k):
                                    cl.append([-Rc(q, q2, s), -self.f(q, z), -self.d(q2, o, p2), self.f(p2, z2)])
                                if self.partial:
                                    cl.append([-Rc(q, q2, s), -self.f(q, z), -self.sink(q2, o)])
        if self.partial:
            # input still alive while the output already left L(A): no accepted completion allowed
            for s in S:
                for a in range(R):
                    for (s2, o, eq) in trans[(s, a)]:
                        for q in range(k):
                            for p in range(k):
                                cl.append([-Dead(q, s), -self.d(q, a, p), Dead(p, s2)])
                for z in Z:
                    if fin[(s, z)]:
                        for q in range(k):
                            cl.append([-Dead(q, s), -self.f(q, z)])
        # ---- safety
        cl.append([Rs(0, FD.INIT, 1)])
        for s in S:
            for a in range(R):
                for (s2, o, eq) in trans[(s, a)]:
                    for pal in (0, 1):
                        pal2 = 1 if (pal and eq) else 0
                        for q in range(k):
                            for p in range(k):
                                cl.append([-Rs(q, s, pal), -self.d(q, a, p), Rs(p, s2, pal2)])
        for s in S:
            for z in Z:
                if any(eq for (t, eq) in fin[(s, z)]):
                    for q in range(k):
                        cl.append([-Rs(q, s, 1), -self.f(q, z)])
        # ---- nonemptiness: an accepted word with first letter >= 1, found by genuine BFS levels
        N = lambda t, q: self.v('N', t, q)
        for p in range(k):
            ys = []
            for a in range(1, R):
                ys.append(self.d(0, a, p))
            cl.append([-N(1, p)] + ys)
        for t in range(1, k):
            for p in range(k):
                ys = [N(t, p)]
                for q in range(k):
                    for a in range(R):
                        y = self.v('Y', t, q, a, p)
                        cl.append([-y, N(t, q)])
                        cl.append([-y, self.d(q, a, p)])
                        ys.append(y)
                cl.append([-N(t + 1, p)] + ys)
        acc = []
        for q in range(k):
            for z in Z:
                y = self.v('A', q, z)
                cl.append([-y, N(k, q)])
                cl.append([-y, self.f(q, z)])
                acc.append(y)
        cl.append(acc)
        if sb:
            self.bfs_sb()

    def bfs_sb(self):
        """BFS-canonical numbering (Ulyantsev-Zakirzyanov-Shalyto 2015)."""
        k, R, cl = self.k, self.R, self.cl
        t = lambda i, j: self.v('t', i, j)
        par = lambda j, i: self.v('par', j, i)
        m = lambda i, a, j: self.v('m', i, a, j)
        for i in range(k):
            for j in range(k):
                lits = [self.d(i, a, j) for a in range(R)]
                cl.append([-t(i, j)] + lits)
                for l in lits:
                    cl.append([-l, t(i, j)])
        for j in range(1, k):
            cl.append([par(j, i) for i in range(j)])
            for i in range(j):
                # par(j,i) <-> t(i,j) and not t(i',j) for i'<i
                cl.append([-par(j, i), t(i, j)])
                for i2 in range(i):
                    cl.append([-par(j, i), -t(i2, j)])
                cl.append([par(j, i), -t(i, j)] + [t(i2, j) for i2 in range(i)])
        for j in range(1, k - 1):
            for i in range(j):
                for i2 in range(i):
                    cl.append([-par(j, i), -par(j + 1, i2)])
        for i in range(k):
            for j in range(i + 1, k):
                for a in range(R):
                    # m(i,a,j) <-> d(i,a,j) and no smaller letter goes i->j
                    cl.append([-m(i, a, j), self.d(i, a, j)])
                    for a2 in range(a):
                        cl.append([-m(i, a, j), -self.d(i, a2, j)])
                    cl.append([m(i, a, j), -self.d(i, a, j)] + [self.d(i, a2, j) for a2 in range(a)])
        for j in range(1, k - 1):
            for i in range(j):
                for a in range(R):
                    for a2 in range(a):
                        cl.append([-par(j, i), -par(j + 1, i), -m(i, a, j), -m(i, a2, j + 1)])

    def decode(self, model):
        ms = set(l for l in model if l > 0)
        k, R = self.k, self.R
        delta = [[next((p for p in range(k) if self.d(q, a, p) in ms), k) for a in range(R)] for q in range(k)]
        acc = [[self.f(q, z) in ms for z in self.Z] for q in range(k)]
        if any(k in row for row in delta):      # make the implicit sink explicit (state k)
            delta.append([k] * R)
            acc.append([False] * len(self.Z))
        return {'base': self.b, 'k': len(delta), 'delta': delta, 'accept': acc}


def solve(b, k, solver='cadical153', sb=True, verbose=True, partial=True):
    t0 = time.time()
    enc = Enc(b, k, sb, partial)
    nv, nc = enc.pool.top, len(enc.cl)
    with Solver(name=solver, bootstrap_with=enc.cl) as s:
        t1 = time.time()
        r = s.solve()
        t2 = time.time()
        if verbose:
            print(f'base {b} k {k}: vars {nv} clauses {nc} build {t1-t0:.1f}s solve {t2-t1:.1f}s -> {"SAT" if r else "UNSAT"}', flush=True)
        return (enc.decode(s.get_model()) if r else None), (nv, nc, t2 - t1)


if __name__ == '__main__':
    b = int(sys.argv[1]); kmax = int(sys.argv[2])
    import json
    for k in range(1, kmax + 1):
        A, st = solve(b, k)
        if A:
            print(json.dumps(A))
            break

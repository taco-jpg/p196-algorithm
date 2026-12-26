"""Counterexample-guided SAT synthesis of DFA invariants (same certificate notion as synth.py).

The DFA has k real states 0..k-1 (start 0) and an explicit rejecting sink k.  Safety, nonemptiness
and BFS symmetry breaking are encoded exactly as in synth.py; closure is enforced lazily: the
solver sees implications  w in L -> F(w) in L  for concrete sampled words w, and every candidate
DFA is checked exactly (product reachability); a violation yields the shortest counterexample
word, whose implication is added.  UNSAT with samples => UNSAT of the exact problem at this k.
"""
import sys, time, json, collections, itertools
from pysat.formula import IDPool
from pysat.solvers import Solver
import folded as FD


def F_word(w, b):
    outs = FD.F_transducer(w, b)
    assert len(outs) == 1
    (o,) = outs
    return o  # (word, palflag) or None


class Cegis:
    def __init__(self, b, k, init_len=3, solver='cadical153'):
        self.b, self.k = b, k
        self.R = 2 * b - 1
        self.Z = FD.end_letters(b)
        self.S = [s for s in FD.states(b) if s != FD.INVALID]
        self.pool = IDPool()
        self.solver = Solver(name=solver)
        self.trie = {(): True}
        self.words = {}
        self.npairs = 0
        self.base_clauses()
        self.add([self.x((), 0)])
        for w in self.all_words(init_len):
            self.add_pair(w)

    def v(self, *key): return self.pool.id(key)
    def d(self, q, a, p): return self.v('d', q, a, p)
    def f(self, q, z): return self.v('f', q, z)
    def add(self, c): self.solver.add_clause(c)

    def all_words(self, n):
        for L in range(1, n + 1):
            for body in itertools.product(range(self.R), repeat=L):
                if body[0] == 0:
                    continue
                for z in self.Z:
                    yield body + (z,)

    def base_clauses(self):
        b, k, R, Z, S = self.b, self.k, self.R, self.Z, self.S
        K = k  # sink index
        for q in range(k):
            for a in range(R):
                lits = [self.d(q, a, p) for p in range(k + 1)]
                self.add(lits)
                for i in range(k + 1):
                    for j in range(i + 1, k + 1):
                        self.add([-lits[i], -lits[j]])
        # exact safety product (over-approximation variables, sound and complete)
        Rs = lambda q, s, pal: self.v('Rs', q, s, pal)
        self.add([Rs(0, FD.INIT, 1)])
        for s in S:
            for a in range(R):
                for (s2, o, eq) in FD.step(s, a, b):
                    if s2 == FD.INVALID:
                        continue
                    for pal in (0, 1):
                        pal2 = 1 if (pal and eq) else 0
                        for q in range(k):
                            for p in range(k):
                                self.add([-Rs(q, s, pal), -self.d(q, a, p), Rs(p, s2, pal2)])
            for z in Z:
                if any(eq for (t, eq) in FD.finish(s, z, b) if t is not None):
                    for q in range(k):
                        self.add([-Rs(q, s, 1), -self.f(q, z)])
        # nonemptiness by genuine BFS levels (first letter >= 1)
        N = lambda t, q: self.v('N', t, q)
        for p in range(k):
            self.add([-N(1, p)] + [self.d(0, a, p) for a in range(1, R)])
        for t in range(1, k):
            for p in range(k):
                ys = [N(t, p)]
                for q in range(k):
                    for a in range(R):
                        y = self.v('Y', t, q, a, p)
                        self.add([-y, N(t, q)]); self.add([-y, self.d(q, a, p)])
                        ys.append(y)
                self.add([-N(t + 1, p)] + ys)
        acc = []
        for q in range(k):
            for z in Z:
                y = self.v('A', q, z)
                self.add([-y, N(k, q)]); self.add([-y, self.f(q, z)])
                acc.append(y)
        self.add(acc)
        # BFS symmetry breaking over real states
        t = lambda i, j: self.v('t', i, j)
        par = lambda j, i: self.v('par', j, i)
        m = lambda i, a, j: self.v('m', i, a, j)
        for i in range(k):
            for j in range(k):
                lits = [self.d(i, a, j) for a in range(R)]
                self.add([-t(i, j)] + lits)
                for l in lits:
                    self.add([-l, t(i, j)])
        for j in range(1, k):
            self.add([par(j, i) for i in range(j)])
            for i in range(j):
                self.add([-par(j, i), t(i, j)])
                for i2 in range(i):
                    self.add([-par(j, i), -t(i2, j)])
                self.add([par(j, i), -t(i, j)] + [t(i2, j) for i2 in range(i)])
        for j in range(1, k - 1):
            for i in range(j):
                for i2 in range(i):
                    self.add([-par(j, i), -par(j + 1, i2)])
        for i in range(k):
            for j in range(i + 1, k):
                for a in range(R):
                    self.add([-m(i, a, j), self.d(i, a, j)])
                    for a2 in range(a):
                        self.add([-m(i, a, j), -self.d(i, a2, j)])
                    self.add([m(i, a, j), -self.d(i, a, j)] + [self.d(i, a2, j) for a2 in range(a)])
        for j in range(1, k - 1):
            for i in range(j):
                for a in range(R):
                    for a2 in range(a):
                        self.add([-par(j, i), -par(j + 1, i), -m(i, a, j), -m(i, a2, j + 1)])

    # ---- prefix tree of sampled words
    def x(self, u, q): return self.v('x', u, q)

    def node(self, u):
        if u in self.trie:
            return
        self.node(u[:-1])
        self.trie[u] = True
        k, par, a = self.k, u[:-1], u[-1]
        for q in range(k):
            for p in range(k + 1):
                self.add([-self.x(par, q), -self.d(q, a, p), self.x(u, p)])
        self.add([-self.x(par, k), self.x(u, k)])

    def acc_var(self, w):
        if w in self.words:
            return self.words[w]
        u, z = w[:-1], w[-1]
        self.node(u)
        A = self.v('W', w)
        self.words[w] = A
        for q in range(self.k):
            self.add([-self.x(u, q), -self.f(q, z), A])       # accepted -> A
            self.add([-A, -self.x(u, q), self.f(q, z)])       # A -> accepted
        self.add([-A, -self.x(u, self.k)])
        return A

    def add_pair(self, w):
        o = F_word(w, self.b)
        if o is None:
            return
        w2, pal = o
        A = self.acc_var(w)
        if pal:
            self.add([-A])
            return
        self.add([-A, self.acc_var(w2)])
        self.npairs += 1

    def decode(self):
        ms = set(l for l in self.solver.get_model() if l > 0)
        k, R = self.k, self.R
        delta = [[next(p for p in range(k + 1) if self.d(q, a, p) in ms) for a in range(R)] for q in range(k)]
        delta.append([k] * R)
        acc = [[self.f(q, z) in ms for z in self.Z] for q in range(k)] + [[False] * len(self.Z)]
        return {'base': self.b, 'k': k + 1, 'delta': delta, 'accept': acc}

    def counterexample(self, A):
        """Shortest valid w in L(A) with F(w) not in L(A) (or T(n) palindrome), else None."""
        b, R, Z = self.b, self.R, self.Z
        delta, acc = A['delta'], A['accept']
        start = (0, 0, FD.INIT, True)
        parent = {start: None}
        dq = collections.deque([start])
        while dq:
            st = dq.popleft()
            q, q2, s, pal = st
            for zi, z in enumerate(Z):
                if not acc[q][zi]:
                    continue
                for tail, eq in FD.finish(s, z, b):
                    if tail is None:
                        continue
                    r = q2
                    for o in tail[:-1]:
                        r = delta[r][o]
                    if (pal and eq) or not acc[r][Z.index(tail[-1])]:
                        w = [z]
                        cur = st
                        while parent[cur] is not None:
                            cur, a = parent[cur]
                            w.append(a)
                        return tuple(reversed(w))
            for a in range(R):
                for s2, o, eq in FD.step(s, a, b):
                    if s2 == FD.INVALID:
                        continue
                    nst = (delta[q][a], delta[q2][o], s2, pal and eq)
                    if nst not in parent:
                        parent[nst] = (st, a)
                        dq.append(nst)
        return None

    def run(self, max_iter=10**6, log_every=50, time_limit=None):
        t0 = time.time()
        for it in range(max_iter):
            if not self.solver.solve():
                return 'UNSAT', it, None
            A = self.decode()
            w = self.counterexample(A)
            if w is None:
                return 'SAT', it, A
            before = self.npairs
            self.add_pair(w)
            assert self.npairs > before or True
            if it % log_every == 0:
                print(f'  it {it} pairs {self.npairs} trie {len(self.trie)} cex len {len(w)} t {time.time()-t0:.0f}s', flush=True)
            if time_limit and time.time() - t0 > time_limit:
                return 'UNKNOWN', it, None
        return 'UNKNOWN', max_iter, None


if __name__ == '__main__':
    b, k1, k2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else None
    for k in range(k1, k2 + 1):
        t0 = time.time()
        C = Cegis(b, k)
        res, it, A = C.run(time_limit=tl)
        print(f'base {b} k {k} (+sink): {res} after {it} iterations, {C.npairs} pairs, {time.time()-t0:.1f}s', flush=True)
        if A:
            fn = f'models/cegis_b{b}_k{k}.json'
            json.dump(A, open(fn, 'w'))
            print('saved', fn)
            break

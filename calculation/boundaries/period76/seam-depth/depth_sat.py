"""Exact D(w): the largest number of consecutive original N76 edges t = 0, 1, ... that a seam of width w can have accepted.

    python3 depth_sat.py W0 W1      # one line per width W0..W1; needs python-sat

For each w the open-chain CNF of satgen.build is solved for T = 1, 2, ... edges (CaDiCaL).  Every SAT model is re-checked
edge by edge with mw.edge_ok (the Python mirror of mwedgeOK); the first UNSAT T gives D(w) = T - 1.
The seam width is preserved along a chain (N76DeterministicSuccessor), so w is the width of every Q_t.
"""
import sys, time
from pysat.solvers import Cadical195
from satgen import build, decode
from mw import make_edge, edge_ok


def depth(w, tmax=76):
    best, T, t_unsat = None, 1, 0.0
    while T <= tmax:
        cnf, Qv = build(w, T, verbose=False, closed=False)
        s = Cadical195(bootstrap_with=cnf.clauses)
        t0 = time.time()
        sat = s.solve()
        dt = time.time() - t0
        if not sat:
            s.delete()
            return T - 1, best, dt
        Qs = decode(s.get_model(), Qv)
        s.delete()
        for t in range(T):
            assert edge_ok(make_edge(t, Qs[t], Qs[t + 1])), ('model fails the checker', w, T, t)
        best, T = Qs, T + 1
    return tmax, best, 0.0


if __name__ == '__main__':
    for w in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        t0 = time.time()
        d, best, dt = depth(w)
        print('w=%d D=%d  (UNSAT at T=%d in %.1fs; %.1fs in total)  example Q_0=%s' % (w, d, d + 1, dt, time.time() - t0, best[0] if best else None), flush=True)

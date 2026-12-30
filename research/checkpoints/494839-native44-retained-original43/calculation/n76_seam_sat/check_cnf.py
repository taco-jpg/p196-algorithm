#!/usr/bin/env python3
"""Differential test of the CNF encoding against the literal Lean port.
Q_t is fixed by assumptions; the K-step CNF started at phase t must be SAT iff the literal survival
length from Q_t is >= K.  Seeds: orbit seams of a witness chain, perturbations of them, random seams.
Usage: python3 check_cnf.py witnesses.json W18"""
import json, random, sys
from cnf_model import build
from cellspec import phase_tables
from pysat.solvers import Cadical195
from n76_spec import seamGuards, nextSeam

Ps = [phase_tables(t) for t in range(76)]
w = json.load(open(sys.argv[1]))[sys.argv[2]]
n, K, Q = w["width"], w["edges"], w["Q0"]
chain = [Q]
for i in range(K): chain.append(nextSeam(i % 76, chain[-1]))
random.seed(20261223 + n)

def survival(t0, q, cap):
    l = 0
    while l < cap and seamGuards((t0 + l) % 76, q):
        q = nextSeam((t0 + l) % 76, q); l += 1
    return l

N = mism = 0
def run(t0, cap, seams):
    global N, mism
    C, Qv = build(cap, False, n, phases=[(t0 + i) % 76 for i in range(cap)], Ps=Ps)
    for q in seams:
        l = survival(t0, q, cap)
        assum = [Qv[0][j][q[j]] for j in range(n)]
        for k, exp in ((l, True), (l + 1, False)):
            if k < 1 or k > cap: continue
            s = Cadical195(bootstrap_with=C.cl[:C.marks[k]])
            r = s.solve(assumptions=assum); s.delete()
            N += 1
            if r != exp:
                mism += 1; print("MISMATCH width", n, "t0", t0, q, "K", k, "expected", exp, "got", r)

for t0 in range(0, K, 3):                      # chain seams and perturbations of them
    base = chain[t0]; seams = [base[:]]
    for mode in range(1, 6):
        q = base[:]
        if mode <= 2:
            j = random.randrange(n); q[j] = random.randrange(19)
        elif mode <= 4:
            for j in random.sample(range(n), 2): q[j] = min(18, max(0, q[j] + random.choice([-1, 1])))
        else:
            q = [random.randrange(19) for _ in range(n)]
        seams.append(q)
    run(t0, min(40, K - t0 + 3), seams)
for t0 in range(K, 76, 3):                     # later phases: random seams (short survival)
    run(t0, 6, [[random.randrange(19) for _ in range(n)] for _ in range(12)])
print(f"width {n}: differential tests {N}, mismatches {mism}")

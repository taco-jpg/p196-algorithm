"""Validation of n76_reference.py (the hand port of the Lean fixture and checker).  Seeded; exits 1 on any mismatch.

  python3 check_reference.py            # about 30 s

A. the reduced seam-window checker (seamGuards/nextSeam) and a direct port of every block of mwedgeOK
   (MovingWall/Norm, Step, Cert) give the same verdict on 15120 edges at phases t < 76.
B. every ACCEPTED edge is a genuine reverse-and-add step: for several (a,k),
   step(value(template_t(Q,a,k))) == value(template_{t+1}(Z,a',k')) with Python big integers; no rejected edge satisfies it.
C. LEAN-VERIFIED positive family (results/boundaries/seam-period-76/ten-edge-chain.md): the seam [3,9,0,10]++V++[0,10,10,13,5,15,6], len V = 7,
   is accepted by the original edges at phases 5..14 -- the reference must accept them (no false rejection).
D. LEAN-VERIFIED width-four exclusion (results/boundaries/seam-period-76/width-four-exclusion.md, width_four_seven_steps_impossible): no width-4 seam
   has seven accepted original edges at phases 0..6 -- the reference must find none (and it finds some with six).
"""
import random, sys, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n76_reference import *

def integer_ok(t, Q, Z, a, k):
    p, q, r = pieces(t), pieces(t + 1), trims(t)
    n2 = step(val(10, word(p, Q, a, k)))
    return n2 == val(10, word(q, Z, advanceA(r, a), advanceK(r, k)))

bad = 0
dis = collections.Counter()
def report(msg, kind):
    global bad
    bad += 1
    dis[kind] += 1
    print("MISMATCH", msg)

# ---- A + B ---------------------------------------------------------------------------------------------
random.seed(12345)
widths = [0, 1, 2, 3, 4, 5, 6, 8, 12, 18]
pool = [0, 9, 9, 9, 18, 10, 5, 4, 8, 1] + list(range(19))      # biased towards the carry-structured digits
cases = []
for t in range(76):                                             # uniform digits, candidate Z = nextSeam or random
    for _ in range(60):
        w = random.choice(widths)
        Q = [random.randint(0, 18) for _ in range(w)]
        cases.append((t, Q, nextSeam(t, Q)))
        cases.append((t, Q, [random.randint(0, 18) for _ in range(w)]))
for _ in range(6000):                                           # structured digits, Z = nextSeam
    t = random.randrange(76)
    w = random.choice(widths)
    Q = [random.choice(pool) for _ in range(w)]
    cases.append((t, Q, nextSeam(t, Q)))
nacc = nrej = idrej = 0
for t, Q, Z in cases:
    d = mwedgeOK_direct(10, edge_direct(t, Q, Z))
    r = accepted_reduced(t, Q, Z)
    if d != r:
        report("direct=%s reduced=%s t=%d Q=%s Z=%s" % (d, r, t, Q, Z), "direct-vs-reduced")
    if d:
        nacc += 1
        for a, k in ((2, 2), (3, 5), (7, 4), (10, 10)):
            if not integer_ok(t, Q, Z, a, k):
                report("accepted edge is not a reverse-and-add step: t=%d Q=%s Z=%s a=%d k=%d" % (t, Q, Z, a, k), "integer-identity")
    else:
        nrej += 1
        if all(integer_ok(t, Q, Z, a, k) for a, k in ((3, 3), (4, 6))): idrej += 1
print("A/B: %d edges at phases t<76: %d accepted, %d rejected; direct-vs-reduced disagreements %d; "
      "accepted edges failing the integer identity %d; rejected edges that still satisfy it %d"
      % (len(cases), nacc, nrej, dis["direct-vs-reduced"], dis["integer-identity"], idrej))

# ---- C -------------------------------------------------------------------------------------------------
random.seed(7)
lens = collections.Counter()
for _ in range(2000):
    V = [random.randint(0, 18) for _ in range(7)]
    Q = [3, 9, 0, 10] + V + [0, 10, 10, 13, 5, 15, 6]
    n = 0
    for t in range(5, 15):
        if not seamGuards(t, Q): break
        Q = nextSeam(t, Q); n += 1
    lens[n] += 1
    if n != 10: report("N76TenEdgeChain family rejected after %d edges: V=%s" % (n, V), "lean-positive")
print("C: 2000 random V (len 7, entries 0..18): accepted edges at phases 5..14 -> %s; mismatches with the Lean-verified "
      "acceptance %d" % (dict(lens), dis["lean-positive"]))

# ---- D -------------------------------------------------------------------------------------------------
depth = collections.Counter()
for Q in itertools.product(range(19), repeat=4):
    Q = list(Q); n = 0
    while n < 8 and seamGuards(n, Q):
        Q = nextSeam(n, Q); n += 1
    depth[n] += 1
reach = lambda d: sum(c for n, c in depth.items() if n >= d)
if reach(7): report("a width-4 seam passes 7 edges", "lean-width4")
print("D: all 19^4 width-4 seams: survive >=1 step: %d, >=6 steps: %d, >=7 steps: %d (Lean: 0)"
      % (reach(1), reach(6), reach(7)))
print("ALL OK" if not bad else "%d MISMATCH(ES)" % bad)
sys.exit(1 if bad else 0)

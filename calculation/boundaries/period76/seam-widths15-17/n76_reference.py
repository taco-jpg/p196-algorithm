"""Python reference for the original N76 checker (hand port of the Lean definitions; NOT Lean-verified).

Everything is read from the repository's own Lean fixture, nothing is retyped:
  lean/P196/Boundaries/Seam76/AssemblyMod11/Data.lean    rootHeads, outerBands, innerBands, pieces, trims
  lean/P196/Boundaries/Seam76/AssemblyMod11/Core.lean    junction, makeEdge
  lean/P196/Boundaries/Seam76/CycleLift/Junction.lean    localEdge (= makeEdge (pieces t) (pieces (t+1)) Q Z (trims t))
  lean/P196/Bands/MovingWall/{Norm,Step,Cert}.lean   mwtm, norm blocks, mwNext*, mwedgeOK      -> mwedgeOK_direct
  lean/P196/Boundaries/Seam76/DeterministicSuccessor/NextSeam.lean   seamGuards, nextSeam                -> reduced form
Lean fact used (N76DeterministicSuccessor.accepted_iff_nextSeam, LEAN-VERIFIED): for t < 456,
    mwedgeOK 10 (localEdge t Q Z) = true  <->  seamGuards t Q  and  Z = nextSeam t Q.
Lists are least-significant-digit first, as in Lean.  check_reference.py validates this port.
"""
import re, sys, os
from pathlib import Path

REPO = os.environ.get("P196_REPO") or str(next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir()))

def _parse_lists(name):
    src = open(os.path.join(REPO, "lean", "P196", "Boundaries", "Seam76", "AssemblyMod11", "Data.lean")).read()
    m = re.search(r"def " + name + r" : List \(List Nat\) := \[(.*?)\]\n\n", src, re.S)
    body = m.group(1)
    lists = re.findall(r"\[([0-9,\s]*)\]", body)
    return [[int(x) for x in l.split(",") if x.strip()] for l in lists]

rootHeads = _parse_lists("rootHeads")
outerBands = _parse_lists("outerBands")
innerBands = _parse_lists("innerBands")
assert len(rootHeads) == 8 and len(outerBands) == 8 and len(innerBands) == 6
assert all(len(x) == 39 for x in rootHeads) and all(len(x) == 20 for x in outerBands)
assert all(len(x) == 3 for x in innerBands)

def getD(lst, i, d):
    return lst[i] if 0 <= i < len(lst) else d

# ---------------- basic list ops --------------------------------------------------------
def norm(b, w, c):
    out = []
    for v in w:
        t = v + c
        out.append(t % b)
        c = t // b
    return out, c

def rp(W, q):
    return list(W) * q

def zadd(A, B):
    return [x + y for x, y in zip(A, B)]

def pairs(D):
    return zadd(D, D[::-1])

def rotL(Y, d):
    return Y[d:] + Y[:d]

def val(b, ds):
    n = 0
    for d in reversed(ds):
        n = n * b + d
    return n

def digits_of(n):
    return [int(c) for c in str(n)[::-1]]

def step(n):
    return n + int(str(n)[::-1])

# ---------------- fixture ------------------------------------------------------------------
def displacement(t): return t * 10 // 76
def growth(t): return 1 - t % 2

class Pieces:
    __slots__ = ("B", "U", "left", "right", "V", "C")

def pieces(t):
    p = Pieces()
    U = outerBands[t % 8]
    V = innerBands[t % 6]
    s = displacement(t)
    p.B = rootHeads[t % 8]
    p.U = U
    p.left = U[: s % 20]
    p.right = [getD(V, (s + j) % 3, 0) for j in range((3 - s % 3) % 3)]
    p.V = V
    p.C = [getD(V, j % 3, 0) for j in range((2 + (t + 1) // 2) % 6)]
    return p

class Trims:
    __slots__ = ("pB", "pJL", "pJR", "pC")

def trims(t):
    s = displacement(t)
    sn = displacement(t + 1)
    r = Trims()
    r.pB = 1
    r.pJL = 1 + sn // 20 - s // 20
    r.pJR = 1 - ((sn + 2) // 3 - (s + 2) // 3)
    r.pC = 1 + (len(pieces(t).C) + growth(t)) // 6
    return r

def junction(p, Q):
    return list(p.left) + list(Q) + list(p.right)

def word(p, Q, a, k):
    # mwtm B U J V C a k  (LSB-first coefficient list)
    J = junction(p, Q)
    return (list(p.B) + rp(p.U, a) + J + rp(p.V, k) + list(p.C) + rp(p.V[::-1], k)
            + J[::-1] + rp(p.U[::-1], a) + list(p.B[::-1]))

def advanceA(r, a): return a + r.pB + r.pJL - 2
def advanceK(r, k): return k + r.pJR + r.pC - 2

class Edge:
    pass

def makeEdge(p, q, Q, Qn, r):
    E = Edge()
    E.B, E.U, E.J, E.V, E.C = p.B, p.U, junction(p, Q), p.V, p.C
    E.B2, E.U2, E.J2, E.V2, E.C2 = q.B, q.U, junction(q, Qn), q.V, q.C
    E.pB, E.pJL, E.pJR, E.pC = r.pB, r.pJL, r.pJR, r.pC
    return E

# ---------------- direct mwedgeOK (Cert.lean / Norm.lean / Step.lean) -------------------------
def mw_blocks(b, B, U, J, V, C):
    R = {}
    R["DB"], R["eB"] = norm(b, B, 0)
    R["XU1"], R["cU"] = norm(b, U, R["eB"])
    R["YU"], _ = norm(b, U, R["cU"])
    R["DJ"], R["eJ"] = norm(b, J, R["cU"])
    R["XV1"], R["cV"] = norm(b, V, R["eJ"])
    R["YV"], _ = norm(b, V, R["cV"])
    R["DC"], R["eC"] = norm(b, C, R["cV"])
    R["XVb1"], R["cVb"] = norm(b, V[::-1], R["eC"])
    R["YVb"], _ = norm(b, V[::-1], R["cVb"])
    R["DJb"], R["eJb"] = norm(b, J[::-1], R["cVb"])
    R["XUb1"], R["cUb"] = norm(b, U[::-1], R["eJb"])
    R["YUb"], _ = norm(b, U[::-1], R["cUb"])
    R["DBb"], R["g"] = norm(b, B[::-1], R["cUb"])
    R["Lext"] = R["DB"] + R["XU1"]
    R["Mlo"] = R["DJ"] + R["XV1"]
    R["Kmid"] = R["DC"] + R["XVb1"]
    R["Mhi"] = R["DJb"] + R["XUb1"]
    R["Rext"] = R["DBb"] + ([] if R["g"] == 0 else [1])
    return R

def mw_next(b, B, U, J, V, C):
    R = mw_blocks(b, B, U, J, V, C)
    g = R["g"]
    nextB = zadd(R["Lext"], R["Rext"][::-1] + R["YUb"][g:][::-1])
    nextU = zadd(R["YU"], rotL(R["YUb"], g)[::-1])
    nextJ = zadd(R["YU"] + R["Mlo"], R["YUb"][:g][::-1] + (R["Mhi"][::-1] + R["YVb"][g:][::-1]))
    nextV = zadd(R["YV"], rotL(R["YVb"], g)[::-1])
    mid = R["YV"] + (R["Kmid"] + R["YVb"][:g])
    nextC = pairs(mid)
    return R, nextB, nextU, nextJ, nextV, nextC

def mwedgeOK_direct(b, E, why=None):
    def fail(m):
        if why is not None: why.append(m)
        return False
    if not (2 <= b): return fail("base")
    lim = 2 * (b - 1)
    for nm, L in (("B", E.B), ("U", E.U), ("J", E.J), ("V", E.V), ("C", E.C)):
        if any(v > lim for v in L): return fail("bound" + nm)
    if not E.B: return fail("neB")
    if E.B[0] == 0: return fail("extB")
    if not E.U: return fail("neU")
    if not E.V: return fail("neV")
    R, nB, nU, nJ, nV, nC = mw_next(b, E.B, E.U, E.J, E.V, E.C)
    m = len(R["Rext"]) + len(E.U)
    lhs = (R["Lext"] + R["YU"])[:m]
    rhs = R["Rext"][::-1] + R["YUb"][::-1]
    if lhs == rhs: return fail("palindrome-guard")
    if nU != E.U2: return fail("U2")
    if nV != E.V2: return fail("V2")
    if nB != E.B2 + rp(E.U2, E.pB): return fail("B2")
    if nJ != rp(E.U2, E.pJL) + (E.J2 + rp(E.V2, E.pJR)): return fail("J2")
    if nC != rp(E.V2, E.pC) + (E.C2 + rp(E.V2[::-1], E.pC)): return fail("C2")
    return True

# ---------------- reduced (seam-window) form -----------------------------------------------
def mwcU(t):
    p = pieces(t)
    eB = norm(10, p.B, 0)[1]
    return norm(10, p.U, eB)[1]

def lowInlet(t):
    p = pieces(t)
    return norm(10, p.left, mwcU(t))[1]

def highInlet(t, e):
    p = pieces(t)
    c1 = norm(10, p.V, e)[1]
    c2 = norm(10, p.C, c1)[1]
    c3 = norm(10, p.V[::-1], c2)[1]
    return norm(10, p.right[::-1], c3)[1]

def beforeLength(t):
    p = pieces(t)
    return len(p.U) + len(p.left)

def lowBefore(t):
    p = pieces(t)
    eB = norm(10, p.B, 0)[1]
    cU = norm(10, p.U, eB)[1]
    YU = norm(10, p.U, cU)[0]
    return YU + norm(10, p.left, cU)[0]

def highBefore(t, hi):
    p = pieces(t)
    a = norm(10, p.left[::-1], hi)
    b_ = norm(10, p.U[::-1], a[1])
    c = norm(10, p.U[::-1], b_[1])
    return c[0][: growth(t)][::-1] + (b_[0][::-1] + a[0][::-1])

def lowAfter(t, lo):
    p = pieces(t)
    a = norm(10, p.right, lo)
    b_ = norm(10, p.V, a[1])
    return a[0] + b_[0]

def highAfter(t, lo):
    p = pieces(t)
    a = norm(10, p.right, lo)
    b_ = norm(10, p.V, a[1])
    c = norm(10, p.C, b_[1])
    d = norm(10, p.V[::-1], c[1])
    e = norm(10, p.right[::-1], d[1])
    f = norm(10, p.V[::-1], d[1])
    return e[0][::-1] + f[0][growth(t):][::-1]

def targetBefore(t):
    q = pieces(t + 1)
    return rp(q.U, trims(t).pJL) + q.left

def targetAfter(t):
    q = pieces(t + 1)
    return list(q.right) + rp(q.V, trims(t).pJR)

def seamMove(t):
    return max(0, len(targetBefore(t)) - beforeLength(t))

def lowHead(t, lo): return lowAfter(t, lo)[:1]
def highLeft(t, hi): return highBefore(t, hi)[beforeLength(t):]
def highRight(t, lo): return highAfter(t, lo)[: max(0, 1 - growth(t))]

def prefixOut(t, hi):
    return zadd(lowBefore(t), highBefore(t, hi)[: beforeLength(t)])

def suffixOut(t, lo):
    return zadd(lowAfter(t, lo)[1:], highAfter(t, lo)[max(0, 1 - growth(t)):])

def targetPrefix(t): return targetBefore(t)[: beforeLength(t)]
def targetLeft(t): return targetBefore(t)[beforeLength(t):]
def targetRight(t): return targetAfter(t)[: max(0, 1 - seamMove(t))]
def targetSuffix(t): return targetAfter(t)[max(0, 1 - seamMove(t)):]

def seamLow(t, Q): return norm(10, Q, lowInlet(t))
def seamHigh(t, Q): return norm(10, Q[::-1], highInlet(t, 0))

def middleOut(t, lo, hi, X, Y):
    return zadd(X + lowHead(t, lo), highLeft(t, hi) + (Y[::-1] + highRight(t, lo)))

def middleWindow(t, Q):
    X, lo = seamLow(t, Q)
    Y, hi = seamHigh(t, Q)
    return middleOut(t, lo, hi, X, Y)

def nextSeam(t, Q):
    return middleWindow(t, Q)[seamMove(t):][: len(Q)]

def seamGuards(t, Q, why=None):
    def fail(m):
        if why is not None: why.append(m)
        return False
    if any(v > 18 for v in Q): return fail("bound")
    X, lo = seamLow(t, Q)
    Y, hi = seamHigh(t, Q)
    if prefixOut(t, hi) != targetPrefix(t): return fail("prefix")
    mw = middleOut(t, lo, hi, X, Y)
    m = seamMove(t)
    if mw[:m] != targetLeft(t): return fail("left")
    if mw[m + len(Q):] != targetRight(t): return fail("right")
    if suffixOut(t, lo) != targetSuffix(t): return fail("suffix")
    return True

def accepted_reduced(t, Q, Z):
    return seamGuards(t, Q) and list(Z) == nextSeam(t, Q)

def edge_direct(t, Q, Z):
    return makeEdge(pieces(t), pieces(t + 1), Q, Z, trims(t))

if __name__ == "__main__":
    print("fixture ok")
    for t in range(0, 8):
        p = pieces(t); r = trims(t)
        print(t, "s=", displacement(t), "left", len(p.left), "right", len(p.right), "C", len(p.C),
              "trims", r.pB, r.pJL, r.pJR, r.pC, "move", seamMove(t), "bef", beforeLength(t),
              "lowIn", lowInlet(t), "highIn", highInlet(t, 0))

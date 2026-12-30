"""Literal Python port of the Lean N76 fixture and seam checker (read-only spec).
Sources: lean/P196/SeamPeriod76/AssemblyModEleven/{Core,Data}.lean, SeamPeriod76/CycleLift/{PhaseFacts,BorderData,
Normalization,Junction}.lean, SeamPeriod76/DeterministicSuccessor/NextSeam.lean, MovingWall/Norm.lean.
"""
import json, os
_fx = json.load(open(os.path.join(os.path.dirname(__file__), 'fixture.json')))
rootHeads, outerBands, innerBands = _fx['rootHeads'], _fx['outerBands'], _fx['innerBands']
BASE = 10


def norm(lst, c, b=BASE):
    out = []
    for v in lst:
        x = v + c
        out.append(x % b)
        c = x // b
    return out, c


def rp(W, q):
    return list(W) * q


def displacement(t):
    return t * 10 // 76


def growth(t):
    return 1 - t % 2


_pc = {}


def pieces(t):
    if t in _pc:
        return _pc[t]
    U = outerBands[t % 8]
    V = innerBands[t % 6]
    s = displacement(t)
    p = dict(B=rootHeads[t % 8], U=U, left=U[:s % 20],
             right=[V[(s + j) % 3] for j in range((3 - s % 3) % 3)], V=V,
             C=[V[j % 3] for j in range((2 + (t + 1) // 2) % 6)])
    _pc[t] = p
    return p


def trims(t):
    s = displacement(t)
    sn = displacement(t + 1)
    C = pieces(t)['C']
    return dict(pB=1, pJL=1 + sn // 20 - s // 20,
                pJR=max(0, 1 - ((sn + 2) // 3 - (s + 2) // 3)),
                pC=1 + (len(C) + growth(t)) // 6)


def mweB(B): return norm(B, 0)[1]
def mwcU(B, U): return norm(U, mweB(B))[1]
def mwYU(B, U): return norm(U, mwcU(B, U))[0]


def lowInlet(t):
    p = pieces(t)
    return norm(p['left'], mwcU(p['B'], p['U']))[1]


def highInlet(t, e):
    p = pieces(t)
    x = norm(p['V'], e)[1]
    x = norm(p['C'], x)[1]
    x = norm(p['V'][::-1], x)[1]
    return norm(p['right'][::-1], x)[1]


def beforeLength(t):
    p = pieces(t)
    return len(p['U']) + len(p['left'])


def lowBefore(t):
    p = pieces(t)
    return mwYU(p['B'], p['U']) + norm(p['left'], mwcU(p['B'], p['U']))[0]


def highBefore(t, hi):
    p = pieces(t)
    a = norm(p['left'][::-1], hi)
    b = norm(p['U'][::-1], a[1])
    c = norm(p['U'][::-1], b[1])
    return c[0][:growth(t)][::-1] + (b[0][::-1] + a[0][::-1])


def lowAfter(t, lo):
    p = pieces(t)
    a = norm(p['right'], lo)
    b = norm(p['V'], a[1])
    return a[0] + b[0]


def highAfter(t, lo):
    p = pieces(t)
    a = norm(p['right'], lo)
    b = norm(p['V'], a[1])
    c = norm(p['C'], b[1])
    d = norm(p['V'][::-1], c[1])
    e = norm(p['right'][::-1], d[1])
    f = norm(p['V'][::-1], d[1])
    return e[0][::-1] + f[0][growth(t):][::-1]


def targetBefore(t):
    q = pieces(t + 1)
    return rp(q['U'], trims(t)['pJL']) + q['left']


def targetAfter(t):
    q = pieces(t + 1)
    return q['right'] + rp(q['V'], trims(t)['pJR'])


def seamMove(t):
    return max(0, len(targetBefore(t)) - beforeLength(t))


def lowHead(t, lo): return lowAfter(t, lo)[:1]
def highLeft(t, hi): return highBefore(t, hi)[beforeLength(t):]
def highRight(t, lo): return highAfter(t, lo)[:max(0, 1 - growth(t))]


def zadd(a, b):
    return [x + y for x, y in zip(a, b)]


def prefixOut(t, hi): return zadd(lowBefore(t), highBefore(t, hi)[:beforeLength(t)])
def suffixOut(t, lo): return zadd(lowAfter(t, lo)[1:], highAfter(t, lo)[max(0, 1 - growth(t)):])
def targetPrefix(t): return targetBefore(t)[:beforeLength(t)]
def targetLeft(t): return targetBefore(t)[beforeLength(t):]
def targetRight(t): return targetAfter(t)[:max(0, 1 - seamMove(t))]
def targetSuffix(t): return targetAfter(t)[max(0, 1 - seamMove(t)):]


def middleOut(t, lo, hi, X, Y):
    return zadd(X + lowHead(t, lo), highLeft(t, hi) + Y[::-1] + highRight(t, lo))


def seamLow(t, Q): return norm(Q, lowInlet(t))
def seamHigh(t, Q): return norm(Q[::-1], highInlet(t, 0))


def middleWindow(t, Q):
    (X, lo), (Y, hi) = seamLow(t, Q), seamHigh(t, Q)
    return middleOut(t, lo, hi, X, Y)


def nextSeam(t, Q):
    return middleWindow(t, Q)[seamMove(t):][:len(Q)]


def seamGuards(t, Q):
    if any(v > 18 for v in Q):
        return False
    (X, lo), (Y, hi) = seamLow(t, Q), seamHigh(t, Q)
    w = middleOut(t, lo, hi, X, Y)
    m = seamMove(t)
    return (prefixOut(t, hi) == targetPrefix(t) and w[:m] == targetLeft(t)
            and w[m + len(Q):] == targetRight(t) and suffixOut(t, lo) == targetSuffix(t))


# ---------- literal integer-level semantics (independent of every mw* block) ----------

def junction(t, Q):
    p = pieces(t)
    return p['left'] + list(Q) + p['right']


def mwtm(B, U, J, V, C, a, k):
    return (B + U * a + J + V * k + C + V[::-1] * k + J[::-1] + U[::-1] * a + B[::-1])


def word(t, Q, a, k):
    p = pieces(t)
    return mwtm(p['B'], p['U'], junction(t, Q), p['V'], p['C'], a, k)


def val(ws, b=BASE):
    n = 0
    for d in reversed(ws):
        n = n * b + d
    return n


def revnat(n, b=BASE):
    ds = []
    while n:
        ds.append(n % b)
        n //= b
    r = 0
    for d in ds:
        r = r * b + d
    return r


def step(n):
    return n + revnat(n)


def advance(t, a, k):
    r = trims(t)
    return a + r['pB'] + r['pJL'] - 2, k + r['pJR'] + r['pC'] - 2


def integer_edge_holds(t, Q, Z, a=2, k=2):
    a2, k2 = advance(t, a, k)
    return step(val(word(t, Q, a, k))) == val(word(t + 1, Z, a2, k2))

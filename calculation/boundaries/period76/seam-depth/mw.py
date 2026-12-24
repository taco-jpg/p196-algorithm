"""Independent Python model of the Lean MovingWall checker (base 10) and the N76 fixture.

Everything here is transcribed from lean/P196/Bands/MovingWall/{Norm,Step,Cert}.lean and
lean/P196/Boundaries/Seam76/AssemblyMod11/Data.lean.  Lists are least-significant-first.
"""
import json, os

b = 10
_fx = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fixture.json')))
rootHeads, outerBands, innerBands = _fx['rootHeads'], _fx['outerBands'], _fx['innerBands']


def norm(w, c):
    """carry normalisation: (digits, outgoing carry)"""
    out = []
    for v in w:
        s = v + c
        out.append(s % b)
        c = s // b
    return out, c


def rp(W, q):
    return list(W) * q


def val(w):
    r = 0
    for v in reversed(w):
        r = r * b + v
    return r


def digits(N):
    out = []
    while N:
        out.append(N % b)
        N //= b
    return out


def step(N):
    d = digits(N)
    return N + val(d[::-1])


def pairs(D):
    return [x + y for x, y in zip(D, D[::-1])]


def mwtm(B, U, J, V, C, a, k):
    return (list(B) + rp(U, a) + list(J) + rp(V, k) + list(C) + rp(V[::-1], k)
            + list(J[::-1]) + rp(U[::-1], a) + list(B[::-1]))


def rotL(Y, d):
    return Y[d:] + Y[:d]


def comps(B, U, J, V, C):
    """all component normalisations (mirrors Norm.lean)"""
    DB, eB = norm(B, 0)
    XU1, cU = norm(U, eB)
    YU, _ = norm(U, cU)
    DJ, eJ = norm(J, cU)
    XV1, cV = norm(V, eJ)
    YV, _ = norm(V, cV)
    DC, eC = norm(C, cV)
    Vr = V[::-1]
    XVb1, cVb = norm(Vr, eC)
    YVb, _ = norm(Vr, cVb)
    Jr = J[::-1]
    DJb, eJb = norm(Jr, cVb)
    Ur = U[::-1]
    XUb1, cUb = norm(Ur, eJb)
    YUb, _ = norm(Ur, cUb)
    DBb, gam = norm(B[::-1], cUb)
    d = dict(DB=DB, eB=eB, XU1=XU1, cU=cU, YU=YU, DJ=DJ, eJ=eJ, XV1=XV1, cV=cV, YV=YV,
             DC=DC, eC=eC, XVb1=XVb1, cVb=cVb, YVb=YVb, DJb=DJb, eJb=eJb, XUb1=XUb1,
             cUb=cUb, YUb=YUb, DBb=DBb, gam=gam)
    d['Lext'] = DB + XU1
    d['Mlo'] = DJ + XV1
    d['Kmid'] = DC + XVb1
    d['Mhi'] = DJb + XUb1
    d['Rext'] = DBb + ([] if gam == 0 else [1])
    return d


def zw(x, y):
    return [p + q for p, q in zip(x, y)]


def nexts(B, U, J, V, C):
    d = comps(B, U, J, V, C)
    g = d['gam']
    YU, YV, YUb, YVb = d['YU'], d['YV'], d['YUb'], d['YVb']
    nB = zw(d['Lext'], d['Rext'][::-1] + YUb[g:][::-1])
    nU = zw(YU, rotL(YUb, g)[::-1])
    nJ = zw(YU + d['Mlo'], YUb[:g][::-1] + (d['Mhi'][::-1] + YVb[g:][::-1]))
    nV = zw(YV, rotL(YVb, g)[::-1])
    nC = pairs(YV + (d['Kmid'] + YVb[:g]))
    return nB, nU, nJ, nV, nC, d


def edge_ok(E, verbose=False):
    """E = dict(B,U,J,V,C,B2,U2,J2,V2,C2,pB,pJL,pJR,pC): Lean mwedgeOK 10"""
    B, U, J, V, C = E['B'], E['U'], E['J'], E['V'], E['C']
    for L in (B, U, J, V, C):
        if any(v > 18 for v in L):
            return False
    if not B or B[0] == 0 or not U or not V:
        return False
    nB, nU, nJ, nV, nC, d = nexts(B, U, J, V, C)
    Rext, Lext, YU, YUb = d['Rext'], d['Lext'], d['YU'], d['YUb']
    m = len(Rext) + len(U)
    if (Lext + YU)[:m] == Rext[::-1] + YUb[::-1]:
        if verbose: print('palindrome guard fails')
        return False
    if nU != E['U2']:
        if verbose: print('U2 mismatch')
        return False
    if nV != E['V2']:
        if verbose: print('V2 mismatch')
        return False
    if nB != E['B2'] + rp(E['U2'], E['pB']):
        if verbose: print('B2 mismatch')
        return False
    if nJ != rp(E['U2'], E['pJL']) + E['J2'] + rp(E['V2'], E['pJR']):
        if verbose: print('J2 mismatch')
        return False
    if nC != rp(E['V2'], E['pC']) + E['C2'] + rp(E['V2'][::-1], E['pC']):
        if verbose: print('C2 mismatch')
        return False
    return True


# ---------------- N76 fixture ----------------
def displacement(t):
    return t * 10 // 76


def growth(t):
    return 1 - t % 2


def pieces(t):
    U = outerBands[t % 8]
    V = innerBands[t % 6]
    s = displacement(t)
    C = [V[j % 3] for j in range((2 + (t + 1) // 2) % 6)]
    return dict(B=rootHeads[t % 8], U=U, left=U[:s % 20],
                right=[V[(s + j) % 3] for j in range((3 - s % 3) % 3)], V=V, C=C)


def trims(t):
    s = displacement(t)
    sn = displacement(t + 1)
    p = pieces(t)
    return dict(pB=1, pJL=1 + sn // 20 - s // 20,
                pJR=1 - ((sn + 2) // 3 - (s + 2) // 3),
                pC=1 + (len(p['C']) + growth(t)) // 6)


def junction(p, Q):
    return p['left'] + list(Q) + p['right']


def make_edge(t, Q, Q2):
    p, q, r = pieces(t), pieces(t + 1), trims(t)
    return dict(B=p['B'], U=p['U'], J=junction(p, Q), V=p['V'], C=p['C'],
                B2=q['B'], U2=q['U'], J2=junction(q, Q2), V2=q['V'], C2=q['C'],
                pB=r['pB'], pJL=r['pJL'], pJR=r['pJR'], pC=r['pC'])


def next_seam_raw(t, Q):
    """raw nextJ for phase t with seam Q, and its decomposition into
    (prefix match, seam candidate, suffix match) for phase t+1.
    Returns (ok_background, Qnext or None)."""
    p, q, r = pieces(t), pieces(t + 1), trims(t)
    J = junction(p, Q)
    nB, nU, nJ, nV, nC, d = nexts(p['B'], p['U'], J, p['V'], p['C'])
    ok = (nU == q['U'] and nV == q['V'] and nB == q['B'] + rp(q['U'], r['pB'])
          and nC == rp(q['V'], r['pC']) + q['C'] + rp(q['V'][::-1], r['pC']))
    pre = rp(q['U'], r['pJL']) + q['left']
    suf = q['right'] + rp(q['V'], r['pJR'])
    if len(nJ) < len(pre) + len(suf) or nJ[:len(pre)] != pre or nJ[len(nJ) - len(suf):] != suf:
        return ok, None, nJ
    return ok, nJ[len(pre):len(nJ) - len(suf)], nJ


if __name__ == '__main__':
    import random
    random.seed(1)
    # 1. check the template step identity against ordinary integer reverse-and-add
    bad = 0
    for trial in range(300):
        t = random.randrange(0, 456)
        p = pieces(t)
        w = random.randrange(0, 8)
        Q = [random.randrange(19) for _ in range(w)]
        J = junction(p, Q)
        a = random.randrange(2, 6)
        k = random.randrange(2, 6)
        word = mwtm(p['B'], p['U'], J, p['V'], p['C'], a, k)
        if word[0] == 0 or word[-1] == 0:
            pass
        M = val(word)
        M2 = step(M)
        nB, nU, nJ, nV, nC, d = nexts(p['B'], p['U'], J, p['V'], p['C'])
        pred = val(mwtm(nB, nU, nJ, nV, nC, a - 2, k - 2))
        if pred != M2:
            bad += 1
    print('step identity mismatches:', bad, 'of 300')

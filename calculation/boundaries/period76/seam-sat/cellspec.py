"""Cell-level (carry-explicit) description of the N76 seam dynamics, extracted from n76_spec."""
from n76_spec import *

def phase_tables(t):
    """Everything about phase t that is independent of Q."""
    m, g = seamMove(t), growth(t)
    lin, hin = lowInlet(t), highInlet(t, 0)
    # outputs depending on bit lo / hi only
    LH = {lo: lowHead(t, lo) for lo in (0, 1)}            # list len 0/1
    HR = {lo: highRight(t, lo) for lo in (0, 1)}
    HL = {hi: highLeft(t, hi) for hi in (0, 1)}
    okHi = [hi for hi in (0, 1) if prefixOut(t, hi) == targetPrefix(t)]
    okLo = [lo for lo in (0, 1) if suffixOut(t, lo) == targetSuffix(t)]
    return dict(t=t, m=m, g=g, lin=lin, hin=hin, LH=LH, HR=HR, HL=HL, okHi=okHi, okLo=okLo,
                tL=targetLeft(t), tR=targetRight(t))

def F_cell(P, Q):
    """Return (guards_ok, Qnext) using explicit carries f (left->right) and r (right->left)."""
    n = len(Q)
    if any(v > 18 for v in Q): return False, None
    f = [P['lin']]
    for j in range(n):
        f.append((Q[j] + f[j]) // 10)
    r = [0] * (n + 1)          # r[j] = carry INTO position j from the right; r[n-1]=hin
    r[n - 1] = P['hin']
    for j in range(n - 1, -1, -1):
        # carry out of position j going to the left = r[j-1]; store at index j-1 (use offset)
        pass
    rr = {n - 1: P['hin']}
    for j in range(n - 1, -1, -1):
        rr[j - 1] = (Q[j] + rr[j]) // 10
    lo, hi = f[n], rr[-1]
    X = [(Q[j] + f[j]) % 10 for j in range(n)]
    Yrev = [(Q[j] + rr[j]) % 10 for j in range(n)]
    top = P['LH'][lo] + [None]
    s1 = X + P['LH'][lo]
    s2 = P['HL'][hi] + Yrev + P['HR'][lo]
    w = [a + b for a, b in zip(s1, s2)]
    m = P['m']
    ok = (hi in P['okHi'] and lo in P['okLo'] and w[:m] == P['tL'] and w[m + n:] == P['tR'])
    return ok, w[m:m + n]

if __name__ == '__main__':
    import random
    random.seed(5)
    Ps = [phase_tables(t) for t in range(76)]
    bad = 0; cnt = 0
    for t in range(76):
        for _ in range(300):
            Q = [random.randint(0, 18) for _ in range(18)]
            ok, Z = F_cell(Ps[t], Q)
            ok2 = seamGuards(t, Q)
            if ok != ok2: bad += 1
            if ok2:
                cnt += 1
                if Z != nextSeam(t, Q): bad += 1
    print("mismatches", bad, "guard-passing samples", cnt)
    for t in range(76):
        P = Ps[t]
        print(t, 'm', P['m'], 'g', P['g'], 'lin', P['lin'], 'hin', P['hin'], 'okHi', P['okHi'], 'okLo', P['okLo'], 'tL', P['tL'], 'tR', P['tR'], 'LH', P['LH'], 'HR', P['HR'], 'HL', P['HL'])

"""Literal regression for exact formulas and necessary conditions; NOT a proof."""
import random
import sys

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def rev(n, width=None):
    s = str(n)
    return int((s if width is None else s.zfill(width))[::-1])


def F(n):
    return n + rev(n)


def periodic(s, e, p):
    # Low-first digits, with symmetric eroded interval.
    return all(s[i] == s[i+p] for i in range(e, len(s)-e-p))


def checks():
    rng = random.Random(196)
    disjoint = overlap = jumps = 0
    for r in range(1, 9):
        P = 10**r
        caps = range(1, P+1) if r <= 3 else [rng.randrange(1, P+1) for _ in range(10000)]
        for C in caps:
            for sign in (-1, 1):
                if (sign == -1 and C == 1) or (sign == 1 and C == P):
                    continue
                n = (P+sign)*C
                N = F(n)
                if sign == 1:
                    S = C+rev(C)
                else:
                    D = C-1
                    S = 10**len(str(D))+1+D-rev(D)
                assert N == (P+sign)*S
                if rev(n) == n or rev(N) == N:
                    continue
                disjoint += 1
                for h in range(1, r+3):
                    B = 10**h
                    assert N%(B*P-1) and N%(B*P+1)
                if S < P or (sign == -1 and S == P):
                    continue
                overlap += 1
                if sign == 1:
                    x = S-P
                    t, z = 0, x
                    while z%10 == 9:
                        t, z = t+1, z//10
                    A = 10**(r-t)
                    K = P+x+1+10*rev(x, r)
                    assert F(N) == (P+1)*K+11*(A-P)
                else:
                    y = S-P-1
                    assert y > 0
                    t, z = 0, y
                    while z%10 == 0:
                        t, z = t+1, z//10
                    A = 10**(r-t)
                    K = 11*P+y-10*rev(y, r)
                    assert F(N) == (P-1)*K+11*(P-A)
                if t:
                    assert 2*t < r and K%10**t == 0
                    assert 11*P-10*A < K < 11*P+A
                N2 = F(N)
                for h in range(1, r+3):
                    B = 10**h
                    if N2%(B*P-sign) == 0:
                        jumps += 1
                        assert t == 0 and r%h == 0
                        assert (r//h)%2 == int(sign == 1)
                        assert N2//(B*P-sign) == 11*(P+sign)//(B+1)
    print('literal safe disjoint checks:', disjoint)
    print('literal first-overlap checks:', overlap)
    print('observed strict cross-sign factor jumps:', jumps)
    # Independent signed/symmetric raw identities, including true centers.
    identities = 0
    for h in range(1, 12):
        B = 10**h
        for m in range(1, 21):
            r = m*h
            P = 10**r
            if m%2:
                q = [8]+[9 if i%h == 0 else (18 if i//h%2 == 0 else 0) for i in range(1,r)]+[8]
                assert q == q[::-1]
                assert sum(v*10**i for i,v in enumerate(q)) == 10*P-1-11*(P+1)//(B+1)
            else:
                q = [-1]+[0 if i%h == 0 else (9 if i//h%2 == 0 else -9) for i in range(1,r)]+[1]
                assert q == [-v for v in q[::-1]]
                assert sum(v*10**i for i,v in enumerate(q)) == 11*(P-1)//(B+1)
            identities += 1
    print('raw identity checks:', identities)
    # Exercise exact periodic bulk erosion on both signed cap recursions.
    erosion = 0
    for g in (2,3,4):
        B, p = 10**g, 2*g
        a = 600
        M = (B**(2*a)-1)//(B*B-1)
        T = 11*(B-1)
        for sign, X in ((1, T*M), (-1, 10+B*T*M)):
            e = g
            for _ in range(20):
                s = str(X)[::-1]
                assert periodic(s, e, p)
                X = F(X) if sign == 1 else 10**len(s)+X-rev(X)
                e += p+1
                assert periodic(str(X)[::-1], e, p)
                erosion += 1
    print('periodic erosion regression:', erosion)
    print('PASS (finite regression only)')


if __name__ == '__main__':
    checks()

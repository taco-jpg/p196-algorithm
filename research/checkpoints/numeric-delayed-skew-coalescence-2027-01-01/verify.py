"""Exact finite checks for the skew-body delayed coalescence checkpoint.

This is a diagnostic, not a Lean proof and not an all-time existence claim.
Run: python3 verify.py
"""
from itertools import product

def rev(n, m=None):
    s = str(n)
    return int((s if m is None else s.zfill(m))[::-1])

def step(n):
    return n + rev(n)

def pal(n):
    return n == rev(n)

def dc(m, s):
    B = 10**m
    if s >= B-1:
        return False
    j = s+1+rev(s+1, m)
    return s+10*rev(s,m) == j+10*rev(j%B,m)+j//B

def return_candidate(n):
    s = str(n)
    m = len(s)-2
    if m < 2 or int(s[0])+int(s[-1]) not in (5,6,7,8,11,13,15,17):
        return False
    a = 10**m-1-int(s[1:-1])
    return dc(m, a+rev(a,m))

def cases(m):
    r = m-4
    X = 10**(m-2)
    B = 100*X
    for p in product('09', repeat=r//2):
        p = ''.join(p)
        u = p+('9' if r%2 else '')+p[::-1]
        U = int(u or '0')
        raw = [7,10]+[9+int(b) for b in u]+[10,7]
        digits = [0]*m
        for i in range(m//2):
            digits[i] = min(9,raw[i])
            digits[m-1-i] = raw[i]-digits[i]
        if m%2:
            assert raw[m//2] == 18
            digits[m//2] = 9
        A = sum(v*10**i for i,v in enumerate(digits))
        S = 81*X+100*U+7
        assert A+rev(A,m) == S
        J = S+1+rev(S+1,m)
        assert J//B == 1
        assert rev(J%B,m) == 62*X+90*U+16
        assert dc(m,S)
        for c in range(5,9):
            n = c*10*B+10*(B-1-A)
            q = 9*10*B+10*(B-1-A)+2*c-8
            y = (22000*c-84810)*X-11000*U+22*c-2068
            assert len(str(n)) == len(str(q)) == m+2
            assert len(str(step(n))) == m+2
            assert len(str(step(step(n)))) == len(str(step(q))) == m+3
            assert step(step(step(n))) == y == step(step(q))
            assert all(not pal(v) for v in [n,q,step(n),step(step(n)),step(q),y])
            yield y

if __name__ == '__main__':
    count = sum(1 for m in range(4,21) for _ in cases(m))
    assert count == 3064
    print('Concrete safe source pairs:', count)
    total = hits = returns = 0
    for m in range(4,17):
        for n in cases(m):
            total += 1
            for _ in range(200):
                n = step(n)
                if pal(n):
                    hits += 1
                    break
                if return_candidate(n):
                    returns += 1
                    break
    print('200-step return check:', total, 'targets;', hits,
          'palindrome hits;', returns, 'returns')
    assert (total,hits,returns) == (760,90,0)

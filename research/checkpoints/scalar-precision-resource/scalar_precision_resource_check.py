#!/usr/bin/env python3
"""Exact integer diagnostics, not an all-time or Lean certificate."""
import random
import sys
sys.set_int_max_str_digits(0)


def rev(n, k):
    return int(str(n).zfill(k)[::-1])


def step(n):
    return n + int(str(n)[::-1])


def ds(n):
    return sum(map(int, str(n)))


def word(A, B, k, r, m):
    return int(str(A) + str(r)*m + str(B).zfill(k)[::-1])


def carries(n):
    d = list(map(int, str(n)[::-1]))
    c = 0
    cs = []
    for x, y in zip(d, reversed(d)):
        c = (x+y+c)//10
        cs.append(c)
    return cs


def update(A, B, k, r, m):
    assert k >= 1 and m >= 2 and 1 <= r <= 8
    q = 10**k
    a, b = rev(A, k), rev(B, k)
    e, rp = divmod(2*r, 9)
    C = A+B+e
    g = int(C >= q)
    delta = int((a+b)//q != e)
    K = k+max(g, delta)
    if g:
        X, Y, M = C, (rp-e)*q+a+b, m-1
    elif delta:
        X, Y, M = 10*C+rp, (rp-e)*q+a+b, m-2
    else:
        X, Y, M = C, a+b-e*q, m
    Y = rev(Y, K)
    n = word(A, B, k, r, m)
    np = step(n)
    assert np == word(X, Y, K, rp, M)
    assert len(str(np)) == len(str(n))+g
    if g:
        assert (X-Y)%9 == (2*e-rp)%9 != 0
        assert str(np) != str(np)[::-1]
    else:
        t = e
        R = H = 0
        for i in range(1, k+1):
            t = ((A//10**(i-1))%10+(B//10**(i-1))%10+t)//10
            if i < k:
                R += t*10**(k-1-i)
                H += t
        assert t == 0
        assert a+b-e*q-rev(C, k) == 99*R-11*e*10**(k-1)
        assert 9*H == ds(A)+ds(B)+e-ds(C)
        assert R >= (10**H-1)//9
        if not e and ds(A)+ds(B)>9*k:
            assert R > 0
            assert str(np) != str(np)[::-1]
    D = ds(n)-r*len(str(n))
    Dp = ds(np)-rp*len(str(np))
    assert Dp == 2*D+9*(e*len(str(n))-sum(carries(n)))-g*rp
    h = 0
    while K > 1 and X%10 == rp and Y%10 == rp:
        X, Y, K, M = X//10, Y//10, K-1, M+2
        h += 1
    assert M == m-g-2*(1-g)*delta+2*h
    assert np == word(X, Y, K, rp, M)
    return X, Y, K, rp, M


def obstruction(k, m):
    A = int('1'+'6'*(k-1)); B = int('4'+'9'*(k-1))
    n0 = word(A, B, k, 3, m)
    n1 = step(n0); n2 = step(n1); n3 = step(n2)
    A1 = int('6'*(k-1)+'56'); B1 = int('55'+'6'*(k-2)+'7')
    A2 = int('122'+'3'*(k-3)+'24'); B2 = int('12'+'3'*(k-3)+'243')
    assert n1 == word(A1, B1, k+1, 6, m-2)
    assert n2 == word(A2, B2, k+2, 3, m-3)
    assert ds(A)+ds(B)-9*k == 6*k-10
    assert rev(A,k)+rev(B,k)-rev(A+B,k) == 11*(10**(k-1)-1)
    assert sum(carries(n0)) == 2*k-2
    assert sum(carries(n1)) == len(str(n1))
    assert sum(carries(n2)) == 0
    assert ds(n2)-3*len(str(n2)) == -7
    assert len(str(n0)) == len(str(n1)) == len(str(n2))-1 == len(str(n3))-1
    assert all(str(x)!=str(x)[::-1] for x in (n0,n1,n2))
    assert str(n3)==str(n3)[::-1]


def diagnostics():
    for r0 in (3,4):
        for s in range(10,19):
            k, m = 64, 180
            n = int('5'+'9'*(k-1)+str(r0)*m+str(s-9)*(k-1)+'0')
            r = r0
            for t in range(600):
                w = str(n); L = len(w)
                bad = [min(i+1,L-i) for i,x in enumerate(w) if x!=str(r)]
                k = max([1]+bad)
                if L-2*k < 1:
                    print(r0,s,t,'stock lost'); break
                n = step(n)
                if str(n)==str(n)[::-1]:
                    print(r0,s,t+1,'palindrome'); break
                r = (2*r)%9
            else:
                print(r0,s,600,'unresolved')


if __name__ == '__main__':
    rng = random.Random(196)
    for _ in range(5000):
        k = rng.randrange(1,31)
        A = rng.randrange(10**(k-1),10**k)
        B = rng.randrange(10**k)
        r = rng.randrange(1,9); m = rng.randrange(4,40)
        nxt = update(A,B,k,r,m)
        if nxt[-1] >= 2:
            update(*nxt)
    for k in range(3,103):
        for m in (4,5,10,100):
            obstruction(k,m)
    print('5000 variable-precision cases and 400 family cases passed')
    diagnostics()

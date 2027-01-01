#!/usr/bin/env python3
"""Exact arithmetic checks for the signed quotient prefix identities.

These checks illustrate the proof in borrow-surplus-obstruction.md.
They are not an all-time palindrome-avoidance proof.
"""
def reverse(n):
    return int(str(n)[::-1])

def digits(n):
    return list(map(int, str(n)[::-1]))

def check(n):
    d = digits(n)
    L = len(d)
    w = L - 1
    s = [x+y for x,y in zip(d,d[::-1])]
    c = [0]
    for q in s:
        c.append((q+c[-1])//10)
    g = c[-1]
    z = [q+c[i]-10*c[i+1] for i,q in enumerate(s)]
    if g:
        z.append(g)
    N = n + reverse(n)
    assert z == digits(N)
    h = K = 0
    for i in range(L+g-1):
        K += z[-1-i]-z[i]
        x,y = c[i+1], c[L-1+g-i]
        h += x-y
        assert K == -g*s[i] + x + 10*y + 9*h
    pal = N == reverse(N)
    assert pal == (all(q<=9 for q in s) if not g
                   else all(q in (0,11) for q in s))
    if n%9:
        return
    a = list(map(int,str(n//9).zfill(L)[::-1]))
    b = []
    prev = borrow = 0
    for x in a:
        borrow = int(prev < x+borrow)
        b.append(borrow)
        prev = x
    e = a[-1]
    assert e in (0,1) and b[-1] == e
    h = K = 0
    for i in range(w):
        x,y = b[i],b[w-1-i]
        h += x-y
        K += d[w-i]-d[i]
        assert K == a[i]+a[w-1-i]-x-10*y+9*(e-h)
        k = i+1
        assert h == (sum(d[:k])+8)//9-sum(d[-(k+1):])//9+e
    return b

def family(r):
    assert r>0 and r%2==0
    half = [3,3,3,2,2]+[9]*r+[14]+[9]*(2*r)
    low = [max(0,q-9) for q in half]
    high = [min(q,9) for q in half]
    n = int(''.join(map(str,high+[0]+low[::-1])))
    N = n+reverse(n)
    P = N+reverse(N)
    assert len(str(n)) == len(str(N)) == 6*r+13
    assert n%99 == N%99 == P%99 == 0
    assert n != reverse(n) and N != reverse(N) and P == reverse(P)
    assert str(N) == '33323'+'0'*r+'4'+'9'*(2*r)+'1'+'0'*(2*r)+'4'+'9'*r+'22333'
    check(n)
    b = check(N)
    h = 0
    H = []
    for x,y in zip(b[:-1],b[-2::-1]):
        h += x-y
        H.append(h)
    assert H[5+r-1] == r and H[6+3*r-1] == -r

if __name__ == '__main__':
    for n in range(1,100001):
        check(n)
    for r in range(2,102,2):
        family(r)
    print('Verified 100000 exact one-step identities and 50 examples of the parametric counterfamily.')

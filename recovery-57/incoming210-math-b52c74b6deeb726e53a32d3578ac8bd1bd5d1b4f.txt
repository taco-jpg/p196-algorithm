#!/usr/bin/env python3
"""Deterministic regression tests for the paper proof; not a Lean/all-time certificate."""
from math import gcd
from random import Random

def rev(n, width=None):
    s = str(n) if width is None else str(n).zfill(width)
    return int(s[::-1])

def step(n):
    return n + rev(n)

def make_gate(m, even_digits, q_even):
    d = 2 * len(even_digits)
    B, D = 10**m, 10**d
    zz, qq = [0] * d, [0] * d
    for i, (a, b) in enumerate(zip(even_digits, q_even)):
        k = 2 * i
        zz[k], zz[d - 1 - k] = a, 9 - a
        qq[k] = qq[d - 1 - k] = b
    z = sum(a * 10**i for i, a in enumerate(zz))
    q = sum(a * 10**i for i, a in enumerate(qq))
    n0 = (q * B + q + z + 1) * (B - 1)
    n1 = (D + z) * B**2 - z - 1
    Q = D + 11 * z + 10
    n2 = Q * (B**2 - 1)
    assert step(n0) == n1 and step(n1) == n2
    assert all(rev(n) != n for n in (n0, n1, n2))
    assert n1 % (B - 1) == D - 1
    assert 0 < Q < B and len(str(Q - 1)) == d + 1
    return B, Q, n2

def check_safe_to_contact(B, Q, n):
    T = B * B
    p = len(str(T)) - 1
    x = Q - 1
    clocks = 0
    while x < T:
        assert n == (x + 1) * (T - 1)
        assert n != rev(n) and x % 9 == 1
        e = len(str(x))
        if e % 2 == 0:
            assert x % 11 == 10
        xn = x + 10**e - rev(x)
        assert xn > x
        n = step(n)
        x = xn
        clocks += 1
    delta = x - T
    assert len(str(T)) - 1 == p and p % 2 == 0
    assert delta > 0 and delta % 99 == 9
    assert n == (T + delta + 1) * (T - 1) and n != rev(n)
    return clocks

def carry_word(n):
    s = list(map(int, str(n)[::-1]))
    c, W = 0, 0
    for i, (a, b) in enumerate(zip(s, s[::-1])):
        c = (a + b + c) // 10
        if i < len(s) - 1:
            W = 10 * W + c
    return c, W

def check_ledger(n):
    e, W = carry_word(n)
    y = step(n)
    assert step(y) == (11*y-99*(10*W+1) if e else 2*y-99*W)

def check_short_head(m, q_limit):
    B = 10**m
    count = 0
    for q in range(1, q_limit):
        for r in range(B):
            n = (q*B+r)*(B-1)
            y = step(n)
            if y % (B-1):
                continue
            A = y//(B-1)
            assert A % 9 == (4 if 0 < r <= q else 2)
            if y % (B**2-1) == 0 and n % (B**2-1):
                assert rev(y) == y
            count += 1
    return count

def check_early_switch(B, A):
    n = A*(B*B-1)
    m = len(str(B))-1
    assert 1 <= 1000*A <= B*B
    for p in range(m+1, 2*m):
        C = 10**p
        if n % (C-1):
            continue
        q,r = divmod(n//(C-1), C)
        if q == 0 or r <= q:
            continue
        z = r-q-1
        assert '99' in str(z), (B,A,p,q,r,z)

def main():
    rng = Random(96720261231)
    cases, max_clocks = 0, 0
    for m in (3, 4, 9, 17):
        for a in range(6, 10):
            for b in range(10-a, a):
                B,Q,n2 = make_gate(m,[a],[b])
                max_clocks = max(max_clocks,check_safe_to_contact(B,Q,n2))
                check_early_switch(B,Q)
                cases += 1
    for _ in range(300):
        k = rng.randint(1,20)
        a = [rng.randint(6,9) for _ in range(k)]
        b = [rng.randint(10-v,v-1) for v in a]
        m = 2*k+rng.randint(1,30)
        B,Q,n2 = make_gate(m,a,b)
        max_clocks = max(max_clocks,check_safe_to_contact(B,Q,n2))
        check_early_switch(B,Q)
        check_ledger(n2)
        cases += 1
    switch_cases = 0
    for m in range(3,13):
        B=10**m
        for p in range(m+1,2*m):
            C=10**p
            J=(C-1)//(10**gcd(2*m,p)-1)
            mx=B*B//(1000*J)
            if mx:
                for j in (1,mx,max(1,mx//2)):
                    check_early_switch(B,j*J)
                    switch_cases+=1
    for _ in range(1000):
        check_ledger(rng.randrange(1,10**rng.randint(1,80)))
    preserved = check_short_head(3,10) + check_short_head(4,100)
    print('gate cases',cases,'max finite contact clocks',max_clocks)
    print('extra-factor early-switch test cases',switch_cases)
    print('small exhaustive factor-preserving cases',preserved)
    print('exact physical carry ledger checks passed; no all-time claim')

if __name__ == '__main__':
    main()

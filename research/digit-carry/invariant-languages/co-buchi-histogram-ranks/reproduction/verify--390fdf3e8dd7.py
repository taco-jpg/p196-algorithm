from collections import Counter
from math import gcd

CYCLES = {
    9: [(15666651, 31333302), (31333302, 51666615)],
    3: [(1551, 3102), (3102, 5115)],
    1: [(179971, 359942), (399542, 645535), (564553, 920018),
        (802901, 912109), (299101, 401093), (931040, 971179)],
}

def T(n):
    assert n > 0
    return n + int(str(n)[::-1])

def bad(n):
    s = str(n)
    return s == s[::-1]

def summary(n):
    s = str(n)
    counts = Counter(s)
    return len(s), tuple(counts[str(d)] for d in range(10)), n % 99, bad(n)

def lift(n, k):
    assert k >= 1
    return int(str(n) * k)

def check(g, rows):
    assert any(bad(n) for n, _ in rows)
    for i, (n, m) in enumerate(rows):
        assert T(n) == m, (n, m)
        assert n % 11 == m % 11 == 0
        assert gcd(n, 9) == gcd(m, 9) == g
        assert len(str(n)) == len(str(m))
        assert summary(m) == summary(rows[(i + 1) % len(rows)][0])

for g, rows in CYCLES.items():
    for k in (1, 10, 19, 100):
        check(g, [(lift(n, k), lift(m, k)) for n, m in rows])
    print(f'g={g}: exact cycle and four lifted widths PASS')

# Finite regression checks for the symbolic residue amplification.
for M in (3, 7, 11, 13, 21):
    L = len(str(CYCLES[9][0][0]))
    b = pow(10, L, M)
    order = 1
    a = b
    while a != 1:
        a = a*b % M
        order += 1
    k = M*order
    rows = [(lift(n, k), lift(m, k)) for n, m in CYCLES[9]]
    check(9, rows)
    assert all(n % M == m % M == 0 for n, m in rows)
    print(f'M={M}: zero-residue amplification PASS (k={k})')

print('All exact finite checks PASS. No existence claim.')

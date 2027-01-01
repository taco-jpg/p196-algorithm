#!/usr/bin/env python3
"""Exact finite arithmetic audit; the period-lock theorem is proved on paper.
No finite trajectory here is claimed to be a Lychrel number.
"""
from itertools import product


def carries(q):
    p = len(q)
    assert p and any(x != 9 for x in q)
    lows, highs = [], []
    for c in (0, 1):
        lo = [c]
        for x in q:
            lo.append((x + lo[-1]) // 10)
        if lo[-1] == c:
            lows.append(lo)
        hi = [0] * p + [c]
        for i in range(p - 1, -1, -1):
            hi[i] = (q[i] + hi[i + 1]) // 10
        if hi[0] == c:
            highs.append(hi)
    assert len(lows) == len(highs) == 1
    return lows[0], highs[0]


def gate(q):
    if not q or all(x == 9 for x in q):
        return None
    lo, hi = carries(q)
    if lo[0] == hi[0] == 0 and q[0] > 0:
        return 0
    if lo[0] == hi[0] == 1 and q[0] >= 10 and q[-1] == 9:
        return 1
    return None


def image(q, g):
    lo, hi = carries(q)
    u = [(x + lo[i]) % 10 for i, x in enumerate(q)]
    v = [(x + hi[i + 1]) % 10 for i, x in enumerate(q)]
    return tuple(u[i] + v[(i-g) % len(q)] for i in range(len(q)))


def folded(n):
    s = str(n)
    m = len(s) // 2
    q = tuple(int(s[i]) + int(s[-i-1]) for i in range(m))
    c = 2*int(s[m]) if len(s) % 2 else None
    return q, c


def step(n):
    return n + int(str(n)[::-1])


def audit():
    # True versus raw first growth transition, including all next high bits.
    for q,b in product(range(10,19), (0,1)):
        assert q//10 == (q+1)//10 == 1
        assert q%10+1 == (q+1)%10
        assert (q+b)%10 == (q+b)%10
    n = 46209999
    raw = (13,15,11,9)
    expected = (46209999,146200263,508202904,917405709,1824910428)
    print('Physical/raw center example:')
    for t,g in enumerate((1,0,0,1)):
        q,c = folded(n)
        assert n == expected[t] and q == raw and gate(raw) == g
        lo,hi = carries(raw)
        assert lo[-1] == hi[-1] == g
        print(t, n, raw, c, 'G' if g else 'F')
        if t < 3:
            assert c is None or (c + lo[-1])//10 == hi[-1]
        else:
            assert c == 0 and (c+lo[-1])//10 != hi[-1]
        n = step(n)
        raw = image(raw,g)
    assert n == expected[-1] and folded(n)[0] != raw
    print('physical next', n, folded(n), 'raw',raw)

    # Finite corroboration of minimum anti-reflected stock jump size.
    witnesses = {}
    for d in range(1,7):
        good = []
        for sgn in product((-1,0,1), repeat=d):
            if sgn[0] != 1 or sgn[-1] != 0:
                continue
            if next(x for x in reversed(sgn) if x) != 1:
                continue
            for s in range(d):
                if all(sgn[i] == -sgn[(s-i) % d] for i in range(d)):
                    good.append((sgn,s))
        witnesses[d] = good
    assert all(not witnesses[d] for d in range(1,6))
    assert witnesses[6] == [((1,-1,0,-1,1,0),1)]
    longest = 0
    for a,b in product(range(9), repeat=2):
        q = (18-a,a,9,b,18-b,9)
        assert gate(q) == 1
        out = image(q,1)
        assert out == (9-a,9,9+a,9+b,9,9-b)
        if a and b:
            assert gate(out) == 0
            assert image(out,0) == (19-2*a,9,2*a-1,2*b-1,9,19-2*b)
        count = 0
        while (g := gate(q)) is not None:
            q = image(q,g)
            count += 1
            assert count <= 4
        longest = max(longest,count)
    assert longest == 4
    print('Minimum G-stock jump d=6, unique sign/axis; 81 candidates, max 4 successive gated clocks.')


if __name__ == '__main__':
    audit()

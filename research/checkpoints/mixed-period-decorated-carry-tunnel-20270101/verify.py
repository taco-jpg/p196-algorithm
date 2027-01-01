"""Exact ordinary decimal cross-check of the mixed-period theorem.
The parameter quantifier is proved algebraically in README.md, not by this test.
"""
from itertools import product

def literal(q, c):
    high = [min(x, 9) for x in q]
    low = [x-y for x, y in zip(q, high)]
    return int("".join(map(str, high)) + str(c//2) + "".join(map(str, reversed(low))))

def fold(n):
    d = list(map(int, str(n)))
    m = len(d)//2
    return [d[i]+d[-1-i] for i in range(m)], 2*d[m] if len(d)%2 else None

def rev(n):
    return int(str(n)[::-1])

count = 0
second = {}
for k in range(1, 7):
    for xs in product((9, 18), repeat=k-1):
        q = [a for x in (18,) + xs for a in (x, 0)]
        for m in (1, 2, 4, 7):
            for s in ("H", "L"):
                r = [9,14,4] if s == "H" else [14,4,9]
                n = literal(q+r*m, 18)
                n1 = n+rev(n)
                n2 = n1+rev(n1)
                if s == "H":
                    expect1 = ([9]*(2*k)+[10,4,9]+[14,4,9]*(m-1)+[13], None)
                    expect2 = ([10]+[9]*(2*k-1)+[0,5,14]+[4,9,14]*(m-1)+[3], 8)
                    g = 1
                else:
                    expect1 = ([9]*(2*k)+[5,9,14]+[4,9,14]*(m-1)+[8], None)
                    expect2 = ([18]*(2*k)+[11,9,8]+[10,9,8]*(m-1)+[17], None)
                    g = 0
                assert fold(n1) == expect1 and fold(n2) == expect2
                assert len(str(n1)) == len(str(n))+1
                assert len(str(n2)) == len(str(n1))+g
                assert all(x != rev(x) for x in (n,n1,n2))
                key = k,m,s
                assert second.setdefault(key,n2) == n2
                count += 1
assert count == 504
print("PASS", count, "literal families; exact widths, centers, endpoints, safety, and second-successor coalescence")

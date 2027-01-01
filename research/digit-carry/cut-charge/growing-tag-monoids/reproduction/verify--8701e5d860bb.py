"""Finite exact input table for the parameter-uniform paper proof.
This script checks the base rows, not an infinite orbit.
Python 3, standard library only.
"""

def digit_fold(n):
    digits = [int(x) for x in str(n)][::-1]
    L = len(digits)
    q = tuple(digits[i] + digits[L-1-i] for i in range(L))
    return q[:L//2], digits[L//2] if L % 2 else None, q

def carry_stream(q):
    c = [0]
    e = []
    for v in q:
        t = v + c[-1]
        e.append(t % 10)
        c.append(t // 10)
    return c, e

expected = [
    (57,8,5,(3,2,3),0,0,0,3,10),
    (57,16,0,(6,4,6),0,0,1,6,16),
    (58,7,None,(12,10,10),1,1,0,1,13),
    (58,15,None,(6,2,2),0,0,1,2,15),
    (59,6,6,(8,8,4),0,0,0,4,13),
    (59,12,3,(16,16,8),0,1,1,9,18),
    (60,3,None,(15,14,15),1,1,0,6,17),
    (60,7,None,(12,10,12),1,1,0,3,18),
    (60,14,None,(6,2,6),0,0,1,6,17),
    (61,5,8,(12,8,8),0,1,0,9,16),
]

k = 9
n = int("8" + "233"*k + "5" + "0"*(3*k+1))
i = 12
phase_words = {
    0: ((8,2,3,3,2,3), (3,2)+(3,3,2)*(k-5)+(3,3),
        (2,3,3,2,3,3), 5),
    4: ((6,9,5,8,8,4), (8,8)+(4,8,8)*(k-4),
        (4,8,8,4,9,13), 6),
    9: ((5,6,4,11,8,6), (12,8,8)*(k-3),
        (12,6,1,1,2,10), 8),
}
for t, row in enumerate(expected):
    p, center, q = digit_fold(n)
    L = len(q)
    c, e = carry_stream(q)
    assert n > 0 and str(n) != str(n)[::-1]
    assert i+3 < L//2
    assert c[i] == c[i+3]
    assert c[L-i-3] == c[L-i]
    assert e[L-i] == e[L-i-3]
    actual = (L, p[0], center, p[i:i+3], c[i], c[L-i],
              c[L], e[L-i], max(q))
    assert actual == row, (t,actual,row)
    if t in phase_words:
        P,W,S,d = phase_words[t]
        assert p == P+W+S and center == d
    if t < 9:
        assert (max(q) >= 10 if c[L] == 0 else p[0] != 11)
        n_next = n + int(str(n)[::-1])
        ordinary = int("".join(map(str, ([1] if c[L] else []) + e[::-1])))
        assert n_next == ordinary
        n = n_next

# Verify the explicit first macro formulas as a secondary sanity check.
# General validity is by the elementary digit carry calculation in README.
for k in range(2,51):
    rows = [
        "8"+"233"*k+"5"+"0"*(3*k+1),
        "8"+"233"*(k-1)+"2340"+"332"*k+"8",
        "16"+"466"*(k-1)+"4670764"+"664"*(k-2)+"6656",
        "821"+"311"*(k-1)+"3784"+"113"*(k-1)+"117",
        "1532"+"622"*(k-1)+"8657"+"226"*(k-1)+"245",
    ]
    assert all(int(a)+int(a[::-1])==int(b) for a,b in zip(rows,rows[1:]))
    assert all(a!=a[::-1] for a in rows)
print("Verified exact base carry table and both tag cuts; paper pumping lemma supplies the width induction, not time recurrence.")

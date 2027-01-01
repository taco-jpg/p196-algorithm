"""Replay exact integer witnesses. Finite checks, not an existence proof."""

def step(n):
    return n + int(str(n)[::-1])


def profile(n):
    s = str(n)
    return tuple(int(s[i]) + int(s[-1-i]) for i in range(len(s)//2)), (
        2 * int(s[len(s)//2]) if len(s) % 2 else None)


def projected(a, b, deleted):
    qa, ca = profile(a)
    qb, cb = profile(b)
    return (ca == cb and len(qb)-len(qa) == len(deleted)
            and all(0 < i < len(qb)-1 for i in deleted)
            and tuple(x for i, x in enumerate(qb) if i not in deleted) == qa)


for a, b, d in [(22200999, 2202009299, [2]),
                (10000020, 103000005920, [1, 3]),
                (20000009, 2000000000200109, [2, 3, 5, 6])]:
    a, b = step(a), step(b)
    assert str(a) == str(a)[::-1] and str(b) != str(b)[::-1]
    assert projected(a, b, d), (a, b, profile(a), profile(b), d)
    print('one-clock witness:', a, b)

D = [[2,3,4,5,6], [3,4,5,6,7], [3,4,5,6,7],
     [2,3,4,5,6], [2,3,4,5,6], [2,4,5,6,7],
     [2,4,5,6,7], [2,3,4,5,6], [2,3,4,5,6]]
a, b = 20000009, 200570000000099009
for t, d in enumerate(D):
    assert projected(a, b, d), (t, a, b)
    assert str(b) != str(b)[::-1]
    assert (str(a) == str(a)[::-1]) == (1 <= t <= 4)
    print(t, a, b, profile(a), profile(b))
    a, b = step(a), step(b)
assert profile(a)[0] == (4,4,0,4,4,0)
assert profile(b)[0] == (4,4,8,10,11,15,11,15,3,4,0)
assert 0 not in profile(b)[0][1:-1]
print('exact ninth-clock projection failure:', a, b)

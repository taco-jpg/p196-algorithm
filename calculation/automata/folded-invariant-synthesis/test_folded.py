"""Check the folded transducer against big-integer reverse-and-add (exhaustive small n + random large n)."""
import sys, random
from folded import *

def check(b, N, rnd):
    bad = 0
    tests = list(range(1, N)) + [random.randrange(b**k, b**(k+1)) for k in range(20, 80) for _ in range(rnd)]
    for n in tests:
        t = n + rev(n, b)
        if F_transducer(fold(n, b), b) != {(fold(t, b), is_pal(t, b))}:
            bad += 1
            if bad < 5: print('mismatch', b, n)
    return bad, len(tests)

random.seed(1)
tot = 0
for b in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 26, 32]:
    N = {2: 1 << 17, 3: 3**11, 10: 300000}.get(b, min(b**5, 200000))
    bad, n = check(b, N, 40)
    tot += bad
    print(f'base {b}: {n} integers, {bad} mismatches')
print('FOLDED_TRANSDUCER_OK' if tot == 0 else 'FAIL')

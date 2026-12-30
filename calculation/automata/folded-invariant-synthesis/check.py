"""Independent exact checker for a DFA certificate (JSON from synth.py).

1. Exact product reachability (closure and safety), using folded.py's transducer.
2. Transducer-free property test: for every accepted valid folded word up to a length bound and
   for random accepted words, build an integer n, compute T(n) = n + rev(n) with Python integers,
   and check that fold(T(n)) is accepted and T(n) is not a palindrome.
3. Big-integer replay of the smallest accepted seed.
"""
import sys, json, random
import folded as FD


def run(A, w):
    q = 0
    for a in w[:-1]:
        q = A['delta'][q][a]
    zi = FD.end_letters(A['base']).index(w[-1])
    return A['accept'][q][zi]


def exact_check(A):
    b, k, R = A['base'], A['k'], 2 * A['base'] - 1
    Z = FD.end_letters(b)
    delta, acc = A['delta'], A['accept']
    seen = {(0, 0, FD.INIT, True)}
    stack = list(seen)
    while stack:
        q, q2, s, pal = stack.pop()
        for zi, z in enumerate(Z):
            if not acc[q][zi]:
                continue
            for tail, eq in FD.finish(s, z, b):
                if tail is None:
                    continue
                if pal and eq:
                    return False, ('palindrome', q, q2, s, z)
                r = q2
                for o in tail[:-1]:
                    r = delta[r][o]
                if not acc[r][Z.index(tail[-1])]:
                    return False, ('not closed', q, q2, s, z, tail)
        for a in range(R):
            for s2, o, eq in FD.step(s, a, b):
                if s2 == FD.INVALID:
                    continue
                st = (delta[q][a], delta[q2][o], s2, pal and eq)
                if st not in seen:
                    seen.add(st)
                    stack.append(st)
    return True, len(seen)


def word_to_int(w, b):
    """Some integer n with fold(n) = w (high digit = min(P_i, b-1))."""
    P = list(w[:-1])
    if w[-1] != FD.E:
        P.append(2 * w[-1][1])
        L = 2 * len(P) - 1
    else:
        L = 2 * len(P)
    x = [0] * L
    for i, s in enumerate(P):
        j = L - 1 - i
        if i == j:
            x[i] = s // 2
        else:
            x[j] = min(s, b - 1)
            x[i] = s - x[j]
    return FD.from_digits(x, b)


def accepted_words(A, maxlen):
    b, R = A['base'], 2 * A['base'] - 1
    Z = FD.end_letters(b)
    layer = {(): 0}
    for n in range(maxlen + 1):
        for w, q in layer.items():
            if n == 0:
                continue
            for zi, z in enumerate(Z):
                if A['accept'][q][zi]:
                    yield w + (z,)
        nl = {}
        for w, q in layer.items():
            for a in range(R):
                if n == 0 and a == 0:
                    continue
                nl[w + (a,)] = A['delta'][q][a]
        layer = nl
        if len(layer) > 300000:
            break


def integer_test(A, maxlen, nrand=2000, randlen=200):
    b = A['base']
    cnt = 0
    for w in accepted_words(A, maxlen):
        n = word_to_int(w, b)
        assert FD.fold(n, b) == w
        t = n + FD.rev(n, b)
        if FD.is_pal(t, b) or not run(A, FD.fold(t, b)):
            return False, ('integer counterexample', n)
        cnt += 1
    # random accepted words: random walk restricted to states that can still reach acceptance
    R = 2 * b - 1
    Z = FD.end_letters(b)
    live = {q for q in range(A['k']) if any(A['accept'][q])}
    changed = True
    while changed:
        changed = False
        for q in range(A['k']):
            if q not in live and any(A['delta'][q][a] in live for a in range(R)):
                live.add(q); changed = True
    rng = random.Random(7)
    for _ in range(nrand):
        q, w = 0, []
        L = rng.randrange(1, randlen)
        ok = True
        for i in range(L):
            opts = [a for a in range(R) if A['delta'][q][a] in live and not (i == 0 and a == 0)]
            if not opts:
                ok = False; break
            a = rng.choice(opts); w.append(a); q = A['delta'][q][a]
        ends = [z for zi, z in enumerate(Z) if A['accept'][q][zi]] if ok else []
        if not ends:
            continue
        w = tuple(w) + (rng.choice(ends),)
        n = word_to_int(w, b)
        t = n + FD.rev(n, b)
        if FD.is_pal(t, b) or not run(A, FD.fold(t, b)):
            return False, ('integer counterexample', n)
        cnt += 1
    return True, cnt


def smallest_seed(A, limit=10**6):
    b = A['base']
    for n in range(1, limit):
        if run(A, FD.fold(n, b)):
            return n
    return None


def replay(n, b, steps):
    for i in range(steps):
        n = n + FD.rev(n, b)
        if FD.is_pal(n, b):
            return False, i
    return True, len(FD.digits(n, b))


if __name__ == '__main__':
    A = json.load(open(sys.argv[1]))
    b = A['base']
    ok, info = exact_check(A)
    print('exact product check:', ok, info)
    ok2, info2 = integer_test(A, int(sys.argv[2]) if len(sys.argv) > 2 else 10)
    print('integer property test:', ok2, info2)
    n0 = smallest_seed(A)
    print('smallest accepted n0:', n0, 'base-b digits (msd first):', ''.join('%x' % d if b <= 16 else '[%d]' % d for d in reversed(FD.digits(n0, b))) if n0 else None)
    if n0:
        ok3, info3 = replay(n0, b, 3000)
        print('replay T^1..T^3000(n0): no palindrome' if ok3 else 'PALINDROME', info3, 'digits at end' if ok3 else '')
    print('CERTIFICATE_OK' if ok and ok2 and n0 else 'CERTIFICATE_FAIL')

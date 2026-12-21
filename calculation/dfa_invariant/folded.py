"""Exact folded pair-word encoding of base-b reverse-and-add, as a finite transducer.

A positive integer n with L digits x_0..x_{L-1} (least significant first) has pair word
P_i = x_i + x_{L-1-i}.  Its *folded word* is
    P_0 P_1 ... P_{h-1} E                      if L is even (h = L/2),
    P_0 P_1 ... P_{h-2} C_v                    if L is odd  (centre coefficient P_{h-1} = 2v).
Regular letters are the integers 0..2b-2; end letters are ('E',) and ('C', v), v = 0..b-1.
T(n) = n + rev(n) depends only on the pair word, so F(fold(n)) := fold(T(n)) is well defined.

The transducer reads a folded word outside-in.  State (g, c, e, p):
  g  guessed overflow bit (T(n) has L+g digits),
  c  low-side carry entering the current pair,
  e  carry that the high-side position of the current pair must emit,
  p  previous high-side output digit (only used when g = 1; 1 for the new leading digit).
Reading a regular letter a: choose the high-side incoming carry h in {0,1} with (a+h)//b == e;
the low digit is (a+c)%b, new c = (a+c)//b, new e = h; output letter is
  g=0: low + high    g=1: low + p   (and p := high).
INIT is a separate start state; a first letter 0 (no valid number) goes to the sink INVALID.
"""
from functools import lru_cache

INIT = ('INIT',)
INVALID = ('INVALID',)
E = ('E',)


def C(v):
    return ('C', v)


def end_letters(b):
    return [E] + [C(v) for v in range(b)]


def digits(n, b):
    d = []
    while n:
        d.append(n % b)
        n //= b
    return d


def from_digits(d, b):
    n = 0
    for x in reversed(d):
        n = n * b + x
    return n


def rev(n, b):
    return from_digits(list(reversed(digits(n, b))), b)


def fold(n, b):
    x = digits(n, b)
    L = len(x)
    h = (L + 1) // 2
    P = [x[i] + x[L - 1 - i] for i in range(h)]
    if L % 2 == 0:
        return tuple(P) + (E,)
    return tuple(P[:-1]) + (C(P[-1] // 2),)


def is_pal(n, b):
    d = digits(n, b)
    return d == d[::-1]


def states(b):
    S = [INIT, INVALID]
    for c in (0, 1):
        for e in (0, 1):
            S.append((0, c, e, 0))
            for p in range(b):
                S.append((1, c, e, p))
    return S


def step(s, a, b):
    """Regular letter a from state s -> list of (s', out_letter or None, eq) where eq says the two
    output digits that are mirror images in T(n) are equal (T(n) is a palindrome iff all eq hold)."""
    if s == INVALID:
        return [(INVALID, None, True)]
    if s == INIT:
        if a == 0:
            return [(INVALID, None, True)]
        res = []
        for g in (0, 1):
            res += step((g, 0, g, 1 if g else 0), a, b)
        return res
    g, c, e, p = s
    res = []
    for h in (0, 1):
        if (a + h) // b != e:
            continue
        hi = (a + h) % b
        lo = (a + c) % b
        c2 = (a + c) // b
        if g == 0:
            res.append(((0, c2, h, 0), lo + hi, lo == hi))
        else:
            res.append(((1, c2, h, hi), lo + p, lo == p))
    return res


def finish(s, z, b):
    """End letter z from state s -> list of (tail, eq): tail = output tuple ending in an end letter
    (None = invalid input, no obligation).  Empty list = this run is inconsistent."""
    if s == INVALID:
        return [(None, True)]
    if s == INIT:
        if z == E:
            return []          # empty number
        v = z[1]
        if v == 0:
            return [(None, True)]  # the number 0: no obligation
        out = []
        for g in (0, 1):
            out += finish((g, 0, g, 1 if g else 0), z, b)
        return out
    g, c, e, p = s
    if z == E:
        if e != c:
            return []
        return [((E,), True)] if g == 0 else [((C(p),), True)]
    v = z[1]
    sm = 2 * v + c
    if sm // b != e:
        return []
    y = sm % b
    return [((C(y),), True)] if g == 0 else [((y + p, E), y == p)]


def F_transducer(w, b):
    """Run the transducer on folded word w; return the set of (output word, T(n) is palindrome)."""
    runs = [(INIT, (), True)]
    for a in w[:-1]:
        nr = []
        for s, out, pal in runs:
            for s2, o, eq in step(s, a, b):
                nr.append((s2, out if o is None else out + (o,), pal and eq))
        runs = nr
    outs = set()
    for s, out, pal in runs:
        for tail, eq in finish(s, w[-1], b):
            outs.add(None if tail is None else (out + tail, pal and eq))
    return outs


def unsafe_word(w, b):
    """True iff T(n) is a palindrome for the number n with folded word w
    (claimed criterion: all coefficients <= b-1, or P_0 = b+1 and all coefficients in {0, b+1})."""
    coeffs = list(w[:-1]) + ([2 * w[-1][1]] if w[-1] != E else [])
    if all(x <= b - 1 for x in coeffs):
        return True
    if coeffs[0] == b + 1 and all(x in (0, b + 1) for x in coeffs):
        return True
    return False

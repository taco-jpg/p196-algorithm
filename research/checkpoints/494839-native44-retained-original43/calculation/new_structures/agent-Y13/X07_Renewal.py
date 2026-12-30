#!/usr/bin/env python3
"""Exact local checks for the X07 exponent-doubling identity.

Run with Python 3. No third-party packages. The empty middle plus two
individual blocks suffice by the concatenation argument in the proof.
The separate integer tests exercise concrete examples only.
"""
from collections import Counter
from itertools import product


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


# Columns: exterior, six-cell block, eight-cell block, inner half, midpoint,
# growth, ascending carry, descending carry, displaced digit (0 if no growth).
TABLE = """
G47G930I F9930I F92G930I F92BE2   - 1 1 1 9
7BBE6D39 F59D39 F5C96D39 F5C477   4 0 0 1 0
F349E689 AC9689 AC49E689 AC49EE   8 1 0 1 0
697E4BEI 042GEI 047E4BEI 047E4AD  - 0 1 0 0
CIF8A3AH 185DAH 18F8A3AH 18F8A18  - 1 1 0 7
3CFE9449 99D959 99EE9449 99EE929  G 0 0 1 0
75C99999 9969C9 99999999 9999969  C 0 1 0 0
EB499999 99E949 99999999 99999E9  4 1 0 1 0
576E9999 9944EE 99999999 9999944E - 0 1 0 0
AED89999 999999 99999999 99999999 - 1 0 0 9
169CHIII IIIIII IIIIIIII IIIIIIII I 0 1 1 0
"""


def parse(line):
    fields = line.split()
    blocks = [[int(c, 19) for c in word] if word != '-' else []
              for word in fields[:5]]
    return (*blocks, *map(int, fields[5:]))


ROWS = [parse(line) for line in TABLE.strip().splitlines()]


def word(row, blocks=()):
    left = row[0] + [v for block in blocks for v in row[block]] + row[3]
    return left + row[4] + left[::-1]


def normalize(coeffs, carry):
    digits, carries = [], [carry]
    for coeff in coeffs:
        carry, digit = divmod(coeff + carry, 10)
        digits.append(digit)
        carries.append(carry)
    return digits, carries


def folded(digits):
    return [x + y for x, y in zip(digits, reversed(digits))]


def check_table():
    require(len(ROWS) == 11)
    for t, row in enumerate(ROWS):
        left, six, eight, inner, mid, growth, up, down, lag = row
        require((len(left), len(six), len(eight)) == (8, 6, 8), t)
        require(any(x % 2 for x in left), 'odd coefficient', t)
        raw = word(row)
        digits, carry = normalize(raw, 0)
        cut = len(left)
        require(carry[-1] == growth and carry[cut] == up, 'low', t)
        require(carry[-1-cut] == down, 'high', t)
        require(lag == (digits[-cut] if growth else 0), 'lag', t)
        if growth:
            digits.append(1)
        require(digits[-1] > 0, 'leading digit', t)
        if t < 10:
            require(folded(digits) == word(ROWS[t+1]), 'base', t)
        else:
            require(digits == list(map(int, str(17039 * (10**28 - 1))[::-1])),
                    'terminal base')
        for index, block in [(1, six), (2, eight)]:
            lo, c = normalize(block, up)
            hi_rev, d = normalize(block[::-1], down)
            require(c[-1] == up and d[-1] == down, 'carry', t, index)
            hi = hi_rev[::-1]
            if growth:
                require(hi[-1] == lag, 'shift', t, index)
                hi = [lag] + hi[:-1]
            if t < 10:
                require([a+b for a, b in zip(lo, hi)] == ROWS[t+1][index],
                        'block', t, index)
            else:
                require(set(lo + hi) == {9}, 'terminal insert', index)
    # Direct whole-word check of both orders, including non-symmetric middles.
    for length in range(7):
        for blocks in product((1, 2), repeat=length):
            for t, row in enumerate(ROWS):
                raw = word(row, blocks)
                digits, carry = normalize(raw, 0)
                require(carry[-1] == row[5], 'growth', blocks, t)
                if carry[-1]:
                    digits.append(1)
                if t < 10:
                    require(folded(digits) == word(ROWS[t+1], blocks), 'word', t, blocks)
                else:
                    val = sum(x*10**i for i, x in enumerate(digits))
                    require(val == 17039 * (10**len(word(ROWS[0], blocks)) - 1),
                            'integer', blocks)


def design(h):
    """Palindromic list of nonnegative counts, for every even h >= 42."""
    for a in range(3):
        extra = h - 14 - 16*a
        if extra >= 0 and extra % 6 == 0:
            return [0]*a + [extra//6] + [0]*a
    raise ValueError('Width outside the construction')


def seed(counts):
    require(counts and counts == counts[::-1] and min(counts) >= 0)
    blocks = []
    for i, repeats in enumerate(counts):
        if i:
            blocks.append(2)
        blocks += [1] * repeats
    coeff = word(ROWS[0], blocks)
    h = len(coeff)//2
    r = [p - 9 for p in coeff[:h]]
    D, E = [7, -5, -2], [0, -6, -9, 9, 6, 0]
    expected = D.copy()
    for a in counts:
        expected.extend([7] + E*(a+1) + [-7])
    expected.extend(-v for v in reversed(D))
    require(r == expected, 'row zero', counts)
    require(r == [-v for v in r[::-1]], 'symmetry', counts)
    # Digits below are most significant first.
    a = [max(-v, 0) for v in r]
    adjustment = (5 * (8 - sum(a))) % 9
    for i in (1, 2):
        inc = min(adjustment, 9 - max(a[i], a[-1-i]))
        a[i] += inc
        a[-1-i] += inc
        adjustment -= inc
    require(adjustment == 0, 'charge', counts)
    q = 10**h - int(''.join(map(str, a)))
    n = (10**h - 1)*q
    require(0 < q < 10**h and q % 9 == 2, 'source', counts)
    require(folded(list(map(int, str(n)))) == coeff, 'realization', counts)
    return h, q, n


def step(n):
    return n + int(str(n)[::-1])


def check_seed(counts):
    h, q, n = seed(counts)
    for t in range(11):
        require(n != int(str(n)[::-1]), 'palindrome', counts, t)
        n = step(n)
        if t == 0:
            require(n >= (10**h-1)*10**h, 'exit', counts)
    require(n == 17039 * (10**(2*h)-1), 'doubling', counts)
    require(n != int(str(n)[::-1]) and 17039 % 9 == 2, 'end', counts)


def previous(target, growth):
    """All possible earlier difference prefixes, relaxing the unseen interior."""
    states = {((), 1, growth, 8)}
    for want in target:
        new = set()
        for prefix, lower, upper, lag in states:
            for r, inner in product(range(-9, 10), (0, 1)):
                # A < 9*10^(m-1) for an m-digit guarded quotient.
                if not prefix and r == -9:
                    continue
                lo, hi = r - lower, -r - inner
                if (hi < 0) != upper:
                    continue
                if lo % 10 - (lag if growth else hi % 10) == want:
                    new.add((prefix + (r,), int(lo < 0), inner, hi % 10))
        states = new
    return {prefix for prefix, *_ in states}


def subtract_window(diff, borrow):
    """Output digits in carry order, starting with the given incoming borrow."""
    digits = []
    for value in diff:
        value -= borrow
        digits.append(value % 10)
        borrow = int(value < 0)
    return digits, borrow


def short_prefix(r):
    """Necessary conditions from delta=10*y+5 and palindromic x.

    Work from the outside in. The two inner borrows are independent
    unknowns. Each enumeration is a superset of realizable prefixes.
    """
    low, _ = subtract_window([-a for a in r], 0)
    for carry_in in (0, 1):
        high, out = subtract_window(r[::-1], carry_in)
        if out != 0:
            continue
        # Low and high three digits of y in outside-to-inside order.
        diff = [a-b for a, b in zip(low[1:], high[::-1])]
        xlo, _ = subtract_window(diff, 0)
        if xlo[0] == 0:
            continue
        for borrow in (0, 1):
            xhi, out = subtract_window([-a for a in diff[::-1]], borrow)
            if out == 1 and xlo == xhi[::-1]:
                return True
    return False


def check_forward(targets):
    """Compare inverse search with an independent forward test on all windows.

    Use base-10000 subtraction on two blocks, allowing either incoming
    high borrow. The middle is arbitrary, so the outer four pairs cannot
    exclude a real history by imposing a condition on that middle.
    """
    edges = {(target, g): set() for target in targets for g in (0, 1)}
    for r in product(range(-9, 10), repeat=4):
        if r[0] == -9:
            continue
        low = (sum(v*10**i for i, v in enumerate(r)) - 1) % 10000
        high = -sum(v*10**(3-i) for i, v in enumerate(r))
        for inner in (0, 1):
            digit, head = divmod(high - inner, 10000)
            g = -digit
            if g:
                head = 8000 + head//10
            new = tuple(int(x)-int(y) for x, y in
                        zip(f'{low:04d}'[::-1], f'{head:04d}'))
            if new in targets:
                edges[new, g].add(r)
    for (target, g), expected in edges.items():
        require(previous(target, g) == expected, 'forward', target, g)


def check_history():
    start = (7, -5, -2, 7)
    only = (-1, -7, -6, 9)
    require(previous(start, 0) == {only})
    require(not previous(start, 1))
    require(not previous(only, 0) and not previous(only, 1))
    layer = {(5,) + digits for digits in product(range(-9, 10), repeat=3)
             if short_prefix((5,) + digits)}
    require(layer == {(5, 0, -5, 0), (5, 0, 0, -5), (5, 0, 0, 0)}, layer)
    targets = {start, only}
    sizes = [len(layer)]
    for _ in range(13):
        targets.update(layer)
        layer = {p for q in layer for g in (0, 1) for p in previous(q, g)}
        sizes.append(len(layer))
    require(sizes == [3, 7, 12, 26, 8, 8, 12, 4, 6, 15, 8, 5, 4, 0], sizes)
    check_forward(targets)
    return sizes


def check_next_exit(h):
    """Check the scalar formula by ordinary decimal reverse-and-add."""
    L = 10**(h-1)
    M = 100*L - 1
    n = M * 11*L
    for t in (1, 2, 4, 8, 16):
        n = step(n)
        q = 11*t*(L-1) + 110
        require(n == M*q and (q > M) == (t == 16), 'next exit', h, t)
    require(n//M - 100*L - 1 == 76*L - 67, 'difference', h)


def check_short_returns():
    # Direct tests of the all-width argument. Search all possible larger exponents.
    counts = Counter()
    for h in range(1, 7):
        H = 10**h
        for q in range(2, H, 9):
            y = step((H-1)*q)
            if y < H*H or str(y) == str(y)[::-1]:
                continue
            z = step(y)
            w = step(z)
            counts['inputs'] += 1
            for k in range(h+1, len(str(w))+1):
                p, rem = divmod(w, 10**k - 1)
                if rem == 0 and p < 10**k and p % 9 == 2:
                    require((k, p) == (h+1, 11*H//10), 'short', h, q, k, p)
                    require(all(str(v) != str(v)[::-1] for v in (z, w)),
                            'palindrome', h, q)
                    counts['returns'] += 1
    require(counts['inputs'] == 61000 and counts['returns'] == 120, counts)
    return counts


if __name__ == '__main__':
    check_table()
    print('Possible short-return prefixes by depth:', check_history())
    for h in range(3, 1001):
        check_next_exit(h)
    for h in range(42, 1001, 2):
        spec = design(h)
        require(seed(spec)[0] == h)
        check_seed(spec)
    for spec in [[0], [1], [0, 0], [3, 0, 2, 0, 3]]:
        check_seed(spec)
    print('PASS. Eleven base steps, 22 block steps, both ancestry tests.')
    print('PASS. All 127 block strings of length 0..6, 480 even widths 42..1000.')
    print('Short returns:', dict(check_short_returns()))
    h, q, n = seed([0])
    print(f'Example h={h}, q={q}, N={n}, step 11={17039 * (10**(2*h)-1)}')

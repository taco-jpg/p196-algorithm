#!/usr/bin/env python3
"""Independent decimal controls for the X07 exit theorem (issue #478).

See reports/dynamics/repunit-quotients/repunit-quotient-three-step-return.md for the all-width proof.
The classification assumes an actual exit. For arbitrary interval inputs
M_h * (M_k / M_g) equals M_k * (M_h / M_g), g = gcd(h, k).
"""
from math import gcd


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def next_integer(n):
    """Ordinary decimal step, independent of the padded scalar formula."""
    return n + int(str(n)[::-1])


def reverse_padded(n, width):
    value = 0
    for _ in range(width):
        n, digit = divmod(n, 10)
        value = 10 * value + digit
    return value


def next_scalar(q):
    m = len(str(q))
    return q + 1 + reverse_padded(10**m - q, m)


def larger_factors(n, h):
    # Every longer all-nines divisor would exceed n.
    return [(k, n // (10**k - 1)) for k in range(h + 1, len(str(n)) + 1)
            if n % (10**k - 1) == 0]


def interval_counterexamples():
    # The second interval input even satisfies f = 2 mod 9.
    for h, k in [(2, 3), (10, 11)]:
        H = 10**h
        mh, mk, mg = H - 1, 10**k - 1, 10**gcd(h, k) - 1
        f = mk // mg
        n = mh * f
        require(H <= f < 2 * H and n == mk * (mh // mg), h, k, f)
        require(n != mk and str(n) != str(n)[::-1], h, k, n)
        if h == 2:
            require(n == 10989, n)
        else:
            require(f % 9 == 2, f)


def check_three_step_return(h):
    """Follow the constructive input through the following exit using integers."""
    power = 10**(h - 1)
    centre = '3' if h % 2 else '66'
    zeros = '0' * ((h - 3) // 2)
    q = 10*power - int('0' + zeros + centre + zeros + '5')
    require(0 < q < 10*power and q % 9 == 2, h, q)
    n = (10*power - 1) * q
    y = next_integer(n)
    z = next_integer(y)
    w = next_integer(z)
    require(y == (10*power - 1) * (15*power - 4), h, y)
    require(z == (10*power - 1) * (55*power + 55), h, z)
    require(all(str(x) != str(x)[::-1] for x in (n, y, z, w)), h, q)
    require(divmod(w, 100*power - 1) == (11*power, 0), h, w)
    require(11*power % 9 == 2, h, w)

    # After the return the next exit falls outside this family.
    for t in (1, 2, 4, 8, 16):
        w = next_integer(w)
        p, rem = divmod(w, 100*power - 1)
        require(rem == 0 and p == 11*t*(power - 1) + 110, h, t, w)
        require((p >= 100*power) == (t == 16), h, t, p)
    require((p - 100*power - 1) % 10 == 3, h, p)


def test():
    interval_counterexamples()
    total = exits = palindromes = 0
    exceptions = []
    for h in range(1, 7):
        H = 10**h
        M = H - 1
        for q in range(2, H, 9):
            total += 1
            n = M * q
            y = next_integer(n)
            f = next_scalar(q)
            require(str(n) != str(n)[::-1] and not larger_factors(n, h), h, q, n)
            require(y == M * f and 0 < f < 2*H and f % 9 == 2, h, q, y, f)

            # Predict the exit from the source digits. Only full-width q can exit.
            a = H - q
            delta = reverse_padded(a, h) - a
            full = len(str(q)) == h
            require((f >= H) == (full and delta >= 0), h, q, f, delta)
            pal = full and delta == 0
            require((str(y) == str(y)[::-1]) == pal, h, q, y)
            expected = [(2*h, 1)] if pal else []
            require(larger_factors(y, h) == expected, h, q, y, expected)
            if f < H:
                continue
            exits += 1
            if pal:
                palindromes += 1
                continue

            z = next_integer(y)
            unit = 1
            while delta % (10 * unit) == 0:
                unit *= 10
            b = delta - 10 * reverse_padded(delta, h)
            require(z == 11*H*H + M*b - 11*(H // unit), h, q, y, z)
            hits = larger_factors(z, h)
            if hits:
                require((h, y, z, hits) == (3, 1494504, 5549445, [(4, 555)]),
                        h, q, y, z, hits)
                exceptions.append(q)

    require((total, exits, palindromes) == (123456, 61222, 222), total, exits, palindromes)
    require(exceptions == [551, 632, 713, 884, 965], exceptions)
    for h in range(3, 101):
        check_three_step_return(h)
    print(f'PASS: {total} guarded inputs at h=1..6, {exits} exits, {palindromes} all-nines hits')
    print(f'{exits - palindromes} nonpalindromic exits, second-step hits only for h=3, q={exceptions}')
    print('1494504 -> 5549445 = 9999 * 555 (quotient 6 mod 9)')
    print('Three-step return plus next exit verified for h=3..100')


if __name__ == '__main__':
    test()

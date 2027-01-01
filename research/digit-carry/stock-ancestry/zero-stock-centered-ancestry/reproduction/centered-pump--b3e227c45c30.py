"""Exact sufficient certificates for centered insertion and common futures.
No search, no altered reversal, no claim of a Lychrel witness.
Words are most-significant digit first. The exponent is an arbitrary Nat.
"""
from dataclasses import dataclass


def normalize(raw, carry):
    out = []
    for q in raw:
        assert 0 <= q <= 18 and carry in (0, 1)
        carry, digit = divmod(q + carry, 10)
        out.append(str(digit))
    return ''.join(out), carry


def sums(x, y):
    assert len(x) == len(y)
    return [int(a) + int(b) for a, b in zip(x, y)]


def rotate_right(w):
    return w[-1] + w[:-1]


def original_step(w):
    return str(int(w) + int(w[::-1]))


@dataclass(frozen=True)
class Pump:
    A: str
    U: str
    C: str
    V: str
    B: str

    def __post_init__(self):
        assert len(self.A) == len(self.B) >= 1
        assert len(self.U) == len(self.V) >= 1
        assert len(self.C) <= 1 and self.A[0] != '0'
        assert all(c in '0123456789' for c in self.A+self.U+self.C+self.V+self.B)

    def word(self, k):
        assert k >= 0
        return self.A + self.U*k + self.C + self.V*k + self.B

    def shifted(self, d):
        assert d >= 0
        return Pump(self.A+self.U*d, self.U, self.C, self.V, self.V*d+self.B)

    def safe(self):
        # All k>=0; a mismatched outer pair is retained by every insertion.
        return self.A != self.B[::-1]

    def advance(self):
        # Physical low exterior, true center, physical high exterior.
        raw = sums(self.B[::-1], self.A)
        b, ell = normalize(raw, 0)
        c, h = normalize([2*int(self.C)] if self.C else [], ell)
        a, g = normalize(raw[::-1], h)
        A, B, C = ('1' if g else '')+a[::-1], b[::-1], c
        # Reflected stock pair; insertion must preserve the original carries.
        block = sums(self.V[::-1], self.U)
        v, ell_out = normalize(block, ell)
        u, h_out = normalize(block[::-1], h)
        if ell_out != ell or h_out != h:
            raise ValueError('insertion changes a true boundary carry')
        U, V = u[::-1], v[::-1]
        if g and not C:
            # even -> odd; move the excess high-cap digit through U^k
            A, C = A[:-1], A[-1]
            if U[-1] != C:
                raise ValueError('even-to-odd recentering guard fails')
            U = rotate_right(U)
        elif g:
            # odd -> even; move the real output center through V^k
            if V[-1] != C:
                raise ValueError('odd-to-even recentering guard fails')
            V, B, C = rotate_right(V), C+B, ''
        result = Pump(A, U, C, V, B)
        assert result.word(0) == original_step(self.word(0))
        return result


def trace(root, clocks):
    assert root.safe()
    rows = [root]
    for _ in range(clocks):
        row = rows[-1].advance()
        if not row.safe():
            raise ValueError('base reaches palindrome (k=0 safety fails)')
        rows.append(row)
    return rows


def equal_future(left, a, right, b, shift):
    """Sufficient identity T^a(left(k)) = T^b(right(k+shift)), all k>=0.
    A negative shift is interpreted on k>=-shift by shifting the left root.
    Any accepted path is safe at every included physical clock.
    """
    if shift >= 0:
        return trace(left, a)[-1] == trace(right, b)[-1].shifted(shift)
    return trace(left, a)[-1].shifted(-shift) == trace(right, b)[-1]


def renewal(root, a, b, d):
    """If true, root after b clocks is a genuine Lychrel seed (not tested witness)."""
    assert d > 0 and a > b >= 0
    return equal_future(root, a, root, b, d)


def cycle_certificate(edges):
    """Edges are (left_root, a, right_root, b, signed_shift).
    Return a finite seed if every exact safe edge is accepted and the net
    parameter shift is positive; otherwise reject. No witness supplied.
    """
    assert edges
    total = 0
    k0 = 0
    for i, (left, a, right, b, d) in enumerate(edges):
        if right != edges[(i+1) % len(edges)][0]:
            raise ValueError('root types do not close a cycle')
        if len(left.U) != len(right.U):
            raise ValueError('different stock periods')
        if not equal_future(left, a, right, b, d):
            raise ValueError('literal common-future identity fails')
        total += d
        k0 = max(k0, -total)
    if total <= 0:
        raise ValueError('cycle does not increase width')
    return int(edges[0][0].word(k0))


def controls():
    # Hand-picked controls: flat, even-to-odd growth, odd-to-even growth.
    examples = [Pump('1','3','','4','2'), Pump('8','8','','9','9'),
                Pump('8','7','7','7','9')]
    for x in examples:
        y = x.advance()
        for k in (0,1,2,7,31):
            assert y.word(k) == original_step(x.word(k))
    # Independent exhaustive local carry/recentering regression, all 2-digit
    # and 3-digit bases with p=1, all inserted digit pairs. NOT an orbit search.
    counts = [0, 0, 0]
    for n in range(10,1000):
        s = str(n)
        for u in '0123456789':
            for v in '0123456789':
                x=Pump(s[0],u,s[1:-1],v,s[-1])
                try:
                    y=x.advance()
                except ValueError:
                    counts[1]+=1
                    continue
                counts[0]+=1
                for k in (1,2,5):
                    assert y.word(k) == original_step(x.word(k))
                    counts[2]+=1
    print('accepted local lifts, rejected guards, exact integer controls:', counts)

if __name__ == '__main__':
    controls()

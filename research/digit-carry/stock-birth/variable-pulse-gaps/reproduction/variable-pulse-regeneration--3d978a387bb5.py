#!/usr/bin/env python3
"""P196 variable pulse fission and gap-midpoint balance, 2027-01-01.

Arithmetic proof checkpoint; not a Lean kernel certificate or existence proof.
Use original positive decimal n -> n + int(str(n)[::-1]). The raw word q
is in ascending digit index, q[i]=a[i]+a[L-1-i], and is FULL, not a
folded approximation. c[0]=0, c[i+1]=(q[i]+c[i])//10. The emitted digit
is d[i]=(q[i]+c[i])%10. Append the final carry iff it is 1. Call the
resulting genuine clocks F and G (no width growth / one digit growth).

For a strict coefficient x != 9 write s(x)=int(x>=10), v(x)=x-9*s(x).
Its ascending and descending carry-out both equal s(x), independent of
carry-in. Since q is symmetric, if q[i-1],q[i] are strict, at G the
new q[i]=v(q[i-1])+v(q[i]): the two incoming bits are s(q[i-1]) and
s(q[i]), and the outgoing bits are their reverse. At F, when the three
consecutive coefficients u,x,w are strict, the new middle coefficient
is 2*x+s(u)+s(w)-20*s(x). Both identities use actual carry directions.

GAP BALANCE. Let strict x,y of opposite signs bound g >= 0 consecutive
nines. Their source positions are b,a=b+g+1. The ascending and descending
carry through a positive gap are opposite. At F its marked nines stay
nine. At G with g>=1, the target has edges E(x),E(y), where
E(x)=x+10-20*s(x), at b+1,a, and g-1 intervening nines. E is always
strict. At G with g=0 the contact at a is x+y-9; this equals 9 exactly
when x+y=18. The nominal new bounding positions are b,a+1. The actual
maximal neutral gap may grow beyond these nominal bounds if edge output
is nine. At F the nominal positions are b,a (including a zero gap).
In all cases where the nominal gap survives, its midpoint advances by
G/2, as does the true reflection center (L-1)/2. If the gap is maximally
extended by eL,eR nonnegative cells beyond its nominal left/right
bounds, twice its center distance D=L-1-b-a changes by eL-eR exactly.
This holds for any physical calendar, not just periodic ones. In the
absence of asymmetric erosion D is constant. A chamber between two
persistent noneroding gap midpoints has fixed physical span, irrespective
of internal fission/mergers; a true center chamber does likewise. Thus
unbounded protected space cannot be obtained just by splitting pulses
inside that chamber. New ancestry or cumulative positive erosion is
necessary for an unbounded D; this is not an impossibility theorem for
arbitrary pulse constructions or for a bounded-width safety invariant.

G FISSION FAMILY. x in 0..4, r,k>=1. Define the palindromic reduced word
V=[x] ++ [9-x,x]^r ++ [8-2*x,x]^k ++ [9-x,x]^r.
Lift each reduced coefficient to a strict q in 0..18 (for 1..8 either
v or v+9 works); choose both endpoints x and choose symmetric even
interior lifts, including the middle. For a pulse P with opposite-sign
neighbors at positive nine gaps, its G expansion is
[10+x] ++ [9]^(2r) ++ [8-x]^(2k) ++ [9]^(2r) ++ [10+x].
Indeed its endpoints follow E and all internal coefficients are adjacent
sums of V. The three child pulses are alternating, complementary at the
new edges. The complement 18-P gives the complemented expansion (since
v(18-z)=9-v(z)). This is a variable-length, variable-count fission rule.
A genuine odd full word is H followed by g nines, N alternating pulses
P,18-P,...,P (N odd), with g nines between them, then g nines and H;
H=18-x, g>=1. It is symmetric, has even central coefficient and q[0]>9,
so it is realizable by a positive decimal seed and its first clock is G.
The actual end packets are [H-9,H-10] and their reversal; every gap
between old pulses decreases by one. The actual new width is L+1,
even, and the central pulse expands by the SAME adjacent-sum identity.
Both actual rows are nonpalindromic because each has odd q=9.

The next clock is necessarily F: its first coefficient is 9-x<=8 for
x>=1; for x=0 it is 9 and the next coefficient 8 forces the descending
carry to be 0. At this F the high singleton K=10+x gives 2*x, while
both edges of the low constant core B=8-x (length 2k) give 2*B+1.
Their sum is 17, not 18. For x<=3 these are strict opposite signs; x=4
creates edge nines instead. This exact first-clock obstruction means the
fission rule alone is NOT an edge-complement-closed recursive grammar.
For the special k=1 dimer, any further F-only interval keeps the singleton
even and the dimer odd as long as the isolated strict pulse model holds;
so such an interval cannot restore edge complement without resegmentation.

NECESSARY LOCAL REGENERATION. A strict palindrome pulse with both
external carries complementary to its endpoint sign has a palindromic
G expansion Q (before contact trimming). If a single contact trims just
one end, the remaining whole word can be palindromic only if Q was
constant (compare Q[i]=Q[m-i] and Q[i+1]=Q[m-i]). For length >=2
this is impossible: at a low endpoint x, Q[0]=x+10 but Q[1]=v(x)+v(y)
<=x+9. At a high endpoint the complementary argument applies.
This excludes the single-pulse, one-sided-contact return unless there
is erosion, splitting, or another change of segmentation; singleton
pulses are the exception. No fixed finite alphabet is assumed.

For a low outer endpoint x, the first emitted edge K=x+10. If the
isolated G expansion starts K,9,..., its reduced values alternate
x,9-x,... through the initial nine run. If this run has odd length, its
first following coefficient is at least 9-x, so cannot equal 18-K=8-x.
An immediate complementary child edge therefore needs an EVEN run of
nines (unless the expansion ends before any such child). Our fission
family realizes every positive even gap and every positive even core
length, rather than merely a finite list of pulse types.

ONE-SIDED EROSION STROKE. For 1<=x<=8 choose strict source columns
with reduced values [x-1,9-x,x,9-x,x+1] and make the middle two raw
coefficients x,18-x. The other raw coefficients may be any strict
lifts. At a true G their four intervening output coefficients are
[8,9,9,10]. The middle contact is complementary and the left nominal
edge erodes by one, right by zero. The gap changes from 0 to 2 and
D increases by one (half a physical column). This can be embedded in
an actual even positive seed with q=[12]+block+rev(block)+[12].
This proves a positive erosion stroke is physically possible, not an
all-time regeneration: the head calendar is autonomous and no return
producing further strokes has been established.

GAP SAFETY DETAIL. Positive q9 directly excludes palindrome. For G
from a gap of length 1, the two new boundary reflected digit pairs,
if left x is low and right y high, are (9,x+1) and (y-10,0).
Thus the gap-0 target remains nonpalindromic unless x=8 AND y=10;
if left high, swap complements. At F from a zero gap between strict
opposite endpoints x,y, a strict inward neighbor of the left endpoint
of the same sign as x makes the emitted reflected digits there differ
by 1; likewise on the right. These are sufficient markers only, not
assertions that the exceptional rows are palindromes.

The executable checks below independently use actual decimal integers
and full words, including true center parity. Finite checking supports
these identities but is not used as a substitute for the algebra.
"""
from itertools import product

STRICT = tuple(x for x in range(19) if x != 9)


def sign(x):
    assert x != 9
    return int(x >= 10)


def red(x):
    return x - 9 * sign(x)


def edge(x):
    return x + 10 - 20 * sign(x)


def lift(v):
    # Strict even lift, preserving reduced value, 0<=v<=9.
    return v + 9 * (v % 2)


def complement(p):
    return [18 - x for x in p]


def raw(n):
    a = [int(d) for d in str(n)[::-1]]
    return [x + y for x, y in zip(a, reversed(a))]


def realize(q):
    assert q == q[::-1] and q[0] > 0
    L = len(q)
    a = [0] * L
    for i in range(L // 2):
        a[i], a[L - 1 - i] = max(0, q[i] - 9), min(9, q[i])
    if L % 2:
        assert q[L // 2] % 2 == 0
        a[L // 2] = q[L // 2] // 2
    n = int(''.join(map(str, a[::-1])))
    assert len(str(n)) == L and raw(n) == q
    return n


def step(n):
    return n + int(str(n)[::-1])


def actual(q, growth):
    n = realize(q)
    nn = step(n)
    out = raw(nn)
    assert len(out) == len(q) + growth
    # Independently compute physical carry digits, verify entire integer.
    c = 0
    emitted = []
    for x in q:
        c, d = divmod(x + c, 10)
        emitted.append(d)
    assert c == growth
    if c:
        emitted.append(c)
    assert nn == int(''.join(map(str, emitted[::-1])))
    assert out == [x + y for x, y in zip(emitted, reversed(emitted))]
    return n, nn, out


def test_local():
    count = 0
    for x, y in product(STRICT, repeat=2):
        _, _, out = actual([12, x, y, y, x, 12], 1)
        assert out[2] == red(x) + red(y)
        count += 1
    for u, x, w in product(STRICT, repeat=3):
        _, _, out = actual([2, u, x, w, w, x, u, 2], 0)
        assert out[2] == 2*x + sign(u) + sign(w) - 20*sign(x)
        count += 1
    for x, y in product(STRICT, repeat=2):
        if sign(x) == sign(y):
            continue
        for g in range(9):
            p = [x] + [9]*g + [y]
            _, _, out = actual([12]+p+p[::-1]+[12], 1)
            if g:
                assert out[2:3+g] == [edge(x)]+[9]*(g-1)+[edge(y)]
            else:
                assert out[2] == x+y-9
            _, nn, f = actual([2]+p+p[::-1]+[2], 0)
            assert f[2:2+g] == [9]*g
            if not g:
                # The adjacent strict inward neighbor of y is its own
                # mirror; this is the F sufficient nonpal marker.
                assert str(nn) != str(nn)[::-1]
            count += 2
    return count


def test_fission():
    count = 0
    for x, r, k, N, g in product(range(5), range(1, 7), range(1, 7),
                                   range(1, 10, 2), range(1, 7)):
        V = [x]+[9-x,x]*r+[8-2*x,x]*k+[9-x,x]*r
        P = [x]+list(map(lift,V[1:-1]))+[x]
        assert P == P[::-1] and P[len(P)//2] % 2 == 0
        assert list(map(red,P)) == V
        H, K, B = 18-x, 10+x, 8-x
        Q = [K]+[9]*(2*r)+[B]*(2*k)+[9]*(2*r)+[K]
        q = [H]
        target = [H-9,H-10]
        for j in range(N):
            q += [9]*g + (P if j%2 == 0 else complement(P))
            target += [9]*(g-1) + (Q if j%2 == 0 else complement(Q))
        q += [9]*g+[H]
        target += [9]*(g-1)+[H-10,H-9]
        n, nn, out = actual(q, 1)
        assert out == target
        assert len(q) % 2 == 1 and len(out) % 2 == 0
        assert str(n) != str(n)[::-1] and str(nn) != str(nn)[::-1]
        nnn = step(nn)
        f = raw(nnn)
        assert len(f) == len(out)
        idx = 2+(g-1)
        assert f[idx] == 2*x
        assert f[idx+2*r+1] == 2*B+1
        assert f[idx]+f[idx+2*r+1] == 17
        count += 1
    return count


def test_erosion():
    seeds = []
    for x in range(1,9):
        p = [lift(x-1), lift(9-x), x,18-x,lift(x+1)]
        q = [12]+p+p[::-1]+[12]
        n, nn, out = actual(q, 1)
        assert out[2:6] == [8,9,9,10]
        D0 = len(q)-1-3-4
        D1 = len(out)-1-2-5
        assert D1 == D0+1
        assert str(nn) != str(nn)[::-1]
        seeds.append((x,n,nn))
    return seeds


def main():
    print('PASS local physical F/G/gap checks:', test_local())
    print('PASS genuine variable fission G,F families:', test_fission())
    print('PASS positive gap-distance erosion strokes:', test_erosion())
    print('Scope: exact finite checks + algebraic conditional identities; no all-time return or Lean kernel verification.')


if __name__ == '__main__':
    main()

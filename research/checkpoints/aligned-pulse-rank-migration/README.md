# Constant-count aligned pulse rank migration (actual FFGFG)

## Scope

For every **even** integer r >= 4, let R=10^r, t=r+1, m=24t,
X=R^t, Z=R^r, T=X^24 and K=11R²+22R+121. Write b_i=1 precisely
when i=jt, 1<=j<=23; otherwise b_i=0. The positive original decimal
source is the signed polynomial

    n0 = sum_{i=0}^m (-1)^i (2+2b_i) R^i.

Five ordinary reverse-and-add clocks F,F,G,F,G (F preserves width and
G increases width by one) give

    O=Z*(1+X²+...+X^22)
    E=ZX*(1+X²+...+X^20)
    Y=132T+22+K(E-O).

The alternative integer

    a=22R+231, b=220R+231
    Y'=132T+22+bE-aO

has the same true width mr+3 and actual next value as Y. All source
ages 0 through 6 inclusive, as well as Y', are nonpalindromes.
Y mod (R-1)=0, whereas Y' mod (R-1)=2079. Also
11*(10R-1) divides Y'. Thus the old factor is released and an
adjacent-rank factor acquired in the same safe connected component.
This is an actual finite theorem, **not** a recursive growth proof.

## Arithmetic and physical realization

The signed base-R local coefficients of rows 0..5 are covered by
the explicit finite borrow/reversal table in AlignedPulseFiveClocks.
The true respective width offsets from mr are 1,1,1,2,2,3. The top
and bottom cap contributions of the last row are 132 and 22; each
interior marker j contributes (-1)^j times [121,22,11] at powers
j-1,j,j+1, giving the closed sum above (marker indices here are
multiples of t, which is odd).

For any packet (a,b) equal to (K,K) or the alternate pair above, the
normalized least-significant-first digit block word is

    (g-r,22) ++ 11 copies of [(g,X-a),(g,b-1)]
            ++ [(g+r,XR-a),(3,131)], g=r(r+1).

The block reversal is physical, including the true most significant
cap. With d=2r+2 all three coefficients c in {K,a,b} satisfy the
same c+10*rev_d(c-1)=32R²+242R+231, where rev_d is padded reversal.
Hence the literal common next has balance

    f(Y)+847+G E=352T+G O, G=968R²-242R-231.

Its suffix is 153 and 352T<=f(Y)<500T; its reversal would be <352T,
so it is nonpalindromic. The old-rank residue follows by R=1.
For S=10R, reduction at S=1 of Y'/11 is
14-12*212+11*230=0, with powers aligned since
10^(r(r+1))=S^r. See the verified proofs for all sign, width,
normalization, and divisibility details.

## Verification

All four Lean sources and their original dependencies were
independently replayed by the root using Lean 4.19.0 and the official
lean4checker. No sorry, admit or native_decide; printed endpoints
only involve propext, Classical.choice, Quot.sound.

- SmallSignedBlock: generic exact signed block physical reversal
  (companion author: infinite-prefixes).
- AlignedPulseFiveClocks: all five actual steps, phase safety, true
  width, and closed output identity (companion author: infinite-prefixes).
- AlignedPulseRank: normalized packet common-next, safety, exact rank
  release/acquisition (expanding-machine).
- AlignedPulseSourceLink: full_rank_migration combines every endpoint
  with the literal source (expanding-machine).
- check.js: independent finite sanity checks, 9 even ranks, 54 actual
  clocks, 72 safe rows, exact BigInt arithmetic. Not the general proof.

The existing CompressedRankBridge dependency lives at
../compressed-rank-relay/CompressedRankBridge.lean. Compile dependency
first and add its theorem directory plus the ordinary project olean
paths to LEAN_PATH; then compile in the order listed.

The source width is 24r(r+1)+1, so the displayed same-family
iteration would demand 48(r+1) more decimal digits for r->r+1.
A constant-five-clock relay cannot do that. No reusable larger source
or unbounded safe component has been established.

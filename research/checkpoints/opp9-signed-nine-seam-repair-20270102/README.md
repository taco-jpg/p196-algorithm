# Signed-nine seam injection and exact two-growth repair

2027-01-02 Pacific. New nonlinear moving-suffix result, distinct from local stack learning, stationary anti-copy transport and terminal centered-18 stock consumption. Paper proof plus direct decimal regression; no Lean kernel or all-time existence claim.

## Exact inverse seam theorem

Use exterior-to-center ordinary folded coefficients, true center, and actual ascending L and descending H carries. Let a suffix U=[a] V [b] have length w>=4; V is anti-reflected (mirror sums 18) and its two endpoints are strict (not 9). Assume a,b are also strict. Write d=a+b-18, r=L into V, s=H into V, e=r+s-1. Thus e in {-1,0,1}. All carries are actual; no prescribed external calendar.

Normalize V ascending with r, obtaining A, and descending with the complementary hypothetical inlet 1-r, obtaining B*. Anti-reflection gives B*_i=9-A_(m-1-i), m=|V|. The actual descending inlet s changes only the last emitted B digit, by e: its raw coefficient is strict so its outgoing carry cannot change. Therefore the actual V ascending exit and descending exit are complementary, even when e!=0. The strict outer coefficients a,b have carry exits independent of their inlet, so the sum S of the two exterior-facing carry exits of U is exactly r+s=1+e.

F: the output on V is anti if and only if e=0 (its total differs from 9m by e). With e=0, the two outer output coefficients have sum 2(a+b)+l+h+1-10(1+S), where l,h are the two outer inlets to U. This is 17+2d+l+h since S=1. It equals 18 iff 2d+l+h=1. Since l,h are bits, this requires d=0 and l+h=1. Hence no nonzero strict endpoint defect can be repaired by a flat clock without moving the cut.

Even-to-odd G: move the cut right by one ordinary pair as in the moving anti suffix checkpoint. The new suffix is the shifted interior A_U[i]+B_U[i-1], i=1,...,w-1. Its middle (excluding the two new endpoints) is exactly anti-reflected even if e!=0, since the only changed B digit in V is omitted. The two new endpoints have sum
    9+e+B_U[0]+A_U[w-1]
  = 9+e+(a+b)+1-10S
  = 18+d-9e.
Consequently exact anti-reflection is recovered if and only if d=9e. In particular an arbitrary single strict endpoint defect of +9 or -9 is annihilated in one genuine even-to-odd G (the endpoint categories force e=+1 or -1 respectively). A +/-2 defect cannot be repaired by either immediate clock under these hypotheses. This is a general exact inverse condition, not a finite search.

## Two unbounded physical injection/repair families

Let W be any finite anti-reflected folded word, including empty. Use the following positive odd-width source raw words (all ordinary entries legal) and actual raw centers.

Negative family: P=[9,9], U=[a,8] W [10,18-a], 11<=a<=18, c=10.
Positive family: P=[9,18,9], U=[a,10] W [8,18-a], 0<=a<=7, c=8.

Both first clocks are genuine G: q0=9, high carry into it is 1 (through the leading 9s from the first strict high coefficient, or from 18 respectively). Both next heads are 10, hence the second clock is necessarily G. In the negative family the ascending inlet to U is 0, true center emits D=0 and high inlet 1, preceding descending digit p=0. Thus first G appends a new ordinary center pair and the new suffix endpoints are a-10 and 19-a, sum 9 (d=-9); its anti interior has first coefficient a-1 (10..17), and complementary last coefficient 19-a. In the positive family the ascending inlet to U is 1, center emits D=9 and high inlet 0, preceding descending digit p=9. The new endpoints are a+10 and 17-a, sum 27 (d=+9); the anti interior begins a+1 (1..8), with complementary last coefficient. These interior identities follow by the same complementary normalization relation and the one-position G offset. All four endpoints required by the inverse seam theorem are strict.

By that theorem, the second G repairs the defect exactly at cut |P|+1. The true width grows twice, the suffix has precisely its original number of ordinary pairs, and the new first suffix coefficient is 2a-20 (negative family) or 2a+2 (positive family), never 9. This follows by direct addition of the first inner ascending digit and the first endpoint descending digit at the second clock, using the carry resets at strict entries. The new suffix is nonconstant regardless of W. The source numeral can be realized by splitting every ordinary coefficient x into upper min(x,9) and lower x-min(x,9), and inserting c/2 at the true center. The initial head coefficient 9 is odd, so the source is nonpalindromic. Both outputs are nonpalindromic: a growth palindrome requires every ordinary source coefficient in {0,11} (moving anti suffix checkpoint); the first source contains an anti pair, the second has strict endpoint sum 9 or 27, incompatible with that set. No virtual head or center is used.

This is a genuine nonlinear exact two-clock compensated return of the suffix property, not a return of the entire numeral. The head becomes 1 after GG, requiring at least three subsequent F clocks before another G. Thus repeating GG by fiat would be invalid. The exterior/center must also supply a second injection after the genuine flat recovery. This is the remaining constructive gate.

## Verification

Executed 24,000 structured family examples (12,000 per sign) with arbitrary generated W, 48,000 original integer reverse-and-add transitions, 72,000 nonpalindromic rows. Every exact repair and first coefficient assertion passed. Further exploratory physical seam histories (allowing strict +/-9 injection immediately followed by a genuine repairing G, or ordinary nonconstant anti preservation) reached total 5 clocks for negative sources and 15 for positive sources; no second compensated injection was found among these examples. This is neither a bound nor evidence of an all-time orbit. The included audit uses genuine decimal arithmetic for the two-clock family; later exploration is folded arithmetic. Lean 4.19/lake unavailable; arithmetic Lean draft is not kernel-verified. Serotine AGENT_LIMIT. No Work or Codex. Decimal Lychrel existence remains unresolved.

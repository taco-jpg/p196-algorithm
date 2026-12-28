# Correlated head-fourteen row with two supplied older steps

Status: source only, independent review and native compilation pending.

## Exact caller

The caller supplies words r, s, t; widths LR, LS, LT; Admissible LS s; Admissible LT t; the SAME maps s -> r and t -> s; and
Prefix r LR 14 (2 + 9 * carry r (LR - 1)) (7 + 9 * carry r (LR - 2)).
There are eleven explicit inputs. No source-width, time, canonicality, extra edge, or bit premise is added. Admissibility of r follows from the existing s -> r map. Consequently U = carry r (LR - 1) and V = carry r (LR - 2) are bits.

## Result

Both supplied transitions are nongrowing, LS = LR and LT = LS, and all three widths are at least five. The result retains the five original logical caller fields and adds target admissibility, both target bit bounds, the widths, both modes, and these correlated rows and ports:

| U | V | r first three | s first three | t first three |
|---|---|---|---|---|
| 0 | 0 | 14,2,7 | 7,1,3 | 3,10,11 |
| 0 | 1 | 14,2,16 | 7,1,8 | 3,10,13 |
| 1 | 0 | 14,11,7 | 7,5,13 | 3,12,16 |
| 1 | 1 | 14,11,16 | 7,5,18 | 3,12,18 |

For s the first-three low carries are (0,0,U), and its reflected carries at LS-1, LS-2, LS-3 are (0,U,1-V). For t the low carries are (0,1,1), and reflected carries are (1,1,V). These are the recursive carries on the identical caller words, not independent Boolean choices.

## First supplied step

The fitted target prefix gives LR >= 5 by the accepted prefix-width result and LS >= 4 by the accepted incoming-width result. If s grows, its outer equation is 14 + 10*K = X + 1 with X <= 18 and K = floor(X/10), which has no solution. The accepted even nongrowing inverse at index zero therefore gives s0 = 7, low1 = 0 and high1 = 0.

For the second column, with X=s1, K=low2 and H=high2, the exact laws are K=floor(X/10), 0=floor((X+H)/10), and 2+9U+10K=2X+H. They give X=1+4U, K=0 and H=U.

For the third column, the laws are K=floor(X/10), U=floor((X+H)/10), and 7+9V+10(K+U)=2X+H. They give X=3+10U+5V, K=U and H=1-V. The proof supplies coefficient bounds and the actual reflected carry bit bounds before each scalar call.

## Second supplied step

The new s prefix has unequal head/third and second/third in every U,V case, so the accepted incoming-width result supplies LT >= 4. Suppose t grows. Its outer quotient and emission laws force t0=16 and low1=1. Its reflected first carry A is a bit, so the delayed first digit (16+A)%10 is at least6. The exact growing second emission is (t1+1)%10+(16+A)%10, hence at least6. This contradicts s1=1+4U <=5. Thus this second supplied step is also nongrowing; no edge into t is used.

The nongrowing outer equations give t0=3, low1=0, high1=1. The second laws K=floor(X/10), 1=floor((X+H)/10), and 1+4U+10(K+1)=2X+H give t1=10+2U, low2=1, high2=1. The third laws K=floor((X+1)/10), 1=floor((X+H)/10), and 3+10U+5V+10(K+1)=2X+1+H give t2=11+5U+2V, low3=1, high3=V.

All reflection rewrites are explicit: L-1-1=L-2 and L-1-2=L-3. The branch widths follow directly from each original PhysicalStep first projection and its proved zero total carry. LR >=5 then transfers to LS and LT.

## Construction and limits

The 425-byte emitted-prefix adapter is copied literally from the separately reviewed FiveSevenNineFourteenThreeOlderRefinement source f30a310e. That source is only a textual donor: the new module imports the original PrefixObstruction and PhysicalTransport modules and their common Foundation, giving four context nodes and four project edges including the new module. The selected original source records and their complete restoration context remain literal.

The eight scalar lemmas are plain Nat arithmetic. Exhaustive local checks cover all coefficient values 0..18 and all relevant carry bits and reproduce exactly the four displayed rows; these checks are author validation, not a native Lean proof or a statement about actual orbit occurrence. The full11 audit has the complete typed example, ordered qualified application, #check and #print axioms query.

This is a necessary incoming classification only. It does not prove that a row occurs on the actual196 orbit, does not add an incoming edge into t, and does not exclude any of the four surviving rows. It does not overlap the separate A0 source or the head3/two-older bound.

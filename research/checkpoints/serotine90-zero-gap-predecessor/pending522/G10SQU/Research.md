# SAME S/Q/U fifth-column refinement for G3=10/11

Status: complete Lean source and full imported audit, not yet Lean-compiled in this lane.

## Statement

The original21 actual196 hypotheses remain unchanged. The entire prior result
`actual196000_terminal100_ten_eleven_fifth` remains the first conjunct.
The appended existential reuses the same original a/K, e/J, b/H witnesses,
retains their entire previous contract, and refines S=columnSum e J,
Q=columnSum a K, U=columnSum p L when G3=10 or G3=11.

The matched (U4,Q4,S4) alternatives are:

| U4 | Q4 | S4 | backQ4 | backS5 | lowQ5 |
|---:|---:|---:|---:|---:|---:|
| 9 | 6 | 12 | 0 | 1 | 0 |
| 9 | 15 | 17 | 1 | 0 | 1 |
| 10 | 7 | 13 | 0 | 0 | 0 |
| 10 | 16 | 17 | 1 | 1 | 1 |
| 11 | 8 | 13 | 0 | 1 | 0 |
| 11 | 17 | 18 | 1 | 0 | 1 |
| 12 | 9 | 14 | 0 | 0 | 0 |
| 12 | 18 | 18 | 1 | 1 | 1 |
| 13 | 9 | 14 | 1 | 0 | 0 |

The U4=12,Q4=9 case also fixes backQ5=0. The U4=13,Q4=9 case
fixes backQ5=1. Here backQj means carry Q (K-j), backSj means
carry S (J-j), and lowQj means carry Q j. Unlisted carries remain
subject to the complete retained physical equations.

The appended result also retains S3=11, Q3=3, lowS4=lowS5=1,
lowQ4=0, backS4=1, and the exact equations
backQ4=(Q4+backQ5)/10,
Q4+20=2*S4+1+backS5,
U4=Q4%10+(3+backQ4)%10.
For the SAME witnesses, Q4=17 or Q4=18 implies S5>=8.

## Supplier reuse and proof structure

The already accepted ancestor-fourth profile selects S3=11,Q3=3
from the retained U3=13 branch. Its J>=7 and K=J,L=K+1 facts make
every new column active. The proof uses the original whole S->Q and Q->U
maps, folded_carry_transition, folded_delay_update and the exact
growing/nongrowing emission identities.

For U4=9,10,11, the existing accepted public
Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
is used with A=3, B=U4-3, p=0. Its interior condition 1<=B<=8 is
proved from the supplied range. This fixes Q4=(U4-3)+9*backQ4 and
lowQ5=backQ4. No generic inverse proof is copied.

Only the boundary outputs12 and13 have new small scalar helpers.
They split the existing carry bit and use quotient/remainder identities.
The S->Q linear balance then fixes S4 and backS5 in the nine rows above.

The actual attachment calls this raw theorem on the SAME existing canonical
rows. Its full21 header adds no D3/D4, age, width, incoming mode or
palindromicity premise. The sixth-column inequality is the original
retained S3=11/S4=18 implication applied to the newly matched Q4=17/18 cases.

## Verification and preserved history

Selected raw source: 83a38dff6a69502be35cb90817e7cbe14c486be9
Selected raw audit: c4038ad7f538b5b3369966351a6ca5270cfa2119
Selected actual source: b95d797ef6adcc5b999d16d18f2fe50d1bb5c754
Selected actual audit: 043714605530933e3046f56549e98edd2f5f7cf6

Author source/API comparison: 83159c8145c279f1a990bb1914a35db79f7fd196,38/38.
The nine written arithmetic leaves were checked as closed numeric identities;
this is not an actual196 witness or a Lean acceptance.

The original generated expanded actual audit selected an earlier existential
because its text extractor required '(∃' without intervening spaces.
That real audit defect is preserved at a76b524d9e39ddab2a05a0e45274f018039a6ea6.
The corrected audit retains the entire final existential, including S3<=12,
all four ancestor branches and the SAME boundary12 ports. Exact repair:
bebb30aee4d87c9c0c2072098526ee6811b1e027.

The raw source has one precompile private-name hygiene adjustment,
twelve_sources hq->_hq. Its hypothesis, proof and public contract are unchanged.
No native failure is imputed to that adjustment.

The prior G10/11 pair has independent source/API peer
a85e5d7dc2c2437bfc821ca392f7d050f2d8af1e,41/41, with all selected source/audit
pins unchanged. Native acceptance of the new pair remains pending Root's gates.
This packet claims no whole-clock elimination and no resolution of P196.

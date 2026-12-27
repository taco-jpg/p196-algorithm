# Head4 eight-target incoming cover

Status: SOURCE_ONLY_NOT_RUN. This source is outside proposed63. It has one public endpoint with six explicit inputs. Native compilation, official checker replay, imported full-type audit, and the complete independent source review remain pending.

## Exact interface

The endpoint is `Direct196Nongrowth.FourThreeTwoFourIncoming.four_three_two_four_incoming_cover`. Its ordered inputs are `p, L, ha, hL, hhead, htarget`: an arbitrary Nat-valued column word, its width, `Admissible L p`, `3 <= L`, emitted outer column4, and exactly the specified eight emitted second/third pairs.

The output retains all six caller premises through the same word and width. It additionally retains carry0, seven carry-bit bounds, all six low/reflected quotient equations, the complete growth split with the exact next width, every correlated source row, and the derived fit `4 <= L`. No canonical clock, binary-column premise, stronger width premise, or original-history premise is added.

## Ordinary equations and fit chronology

The only import is the existing public Foundation `P196.Foundations.LychrelDigitSums`. The proof uses `carry_bounded`, `folded_carry_transition`, `next_column_no_overflow`, `next_column_overflow_outer`, and `next_column_overflow_interior`. It does not call a private declaration from another module.

From the original width3 premise, columns0,1,2 fit before their ordinary transition and emission calls. Carry3 is bounded using `3 <= L`, which also handles the boundary value3 correctly. The low laws are
`low1=p0/10`, `low2=(p1+low1)/10`, `low3=(p2+low2)/10`.
The reflected laws are
`total=(p0+high1)/10`, `high1=(p1+high2)/10`, `high2=(p2+high3)/10`.
Every law remains in the conclusion.

## Nongrowing mode

Total carry0 makes the outer equation `4+10*low1=2*p0+high1`. The reflected outer quotient and bit bound give source head2, low1=0, and high1=0.

The second equation is `s+10*low2=2*p1+high2`; the reflected quotient gives low2=0. The three second-column possibilities are exactly (s,p1,high2)=(3,1,1), (2,1,0), and (4,2,0).

For second3, the third equation is `y+10*(low3+1)=2*p2+high3`, with `low3=p2/10` and `1=(p2+high3)/10`. Target5 gives p2=12/high3=1; target8 gives p2=14/high3=0. Both have low3=1.

For second2 or4, the reflected third quotient is0, so low3=0 and `y=2*p2+high3`. The exact parity bit gives the six remaining rows below. The duplicate source prefix [2,1,1] remains as two correlated rows with different high3 and different emitted third.

## Growing mode and the temporary second3 arm

Total carry1 and the outer equation `4+10*low1=p0+1` give source head13 and low1=1. The second equation is
`s+10*low2=p1+4+high1`.

Both quotient equations are used. If low2=0, then p1<=8, high1=0, and the target set leaves s4/p1=0. If low2=1, p1>=9; the upper bound s<=4 leaves p1=9, while high1=high2. This creates two branches: s3/high1=high2=0 and s4/high1=high2=1.

The s3 branch is retained explicitly until its third equation is available. It gives
`y+10*low3=p2+10`, `low3=(p2+1)/10`.
For the actual bounded word, p2<=8 gives y>=10, and 9<=p2<=18 gives y>=9. Thus it cannot emit either third5 or third8. The private scalar lemma proves the needed contradiction directly from the quotient equation and the two target values.

For source second0, the third law is `y+10*low3=p2+high2` with low3=p2/10. The reflected quotient splits p2=y/high2=low3=0 from p2=y+9/high2=low3=1. For source second9, the retained high2=1 and low2=1 give `y+10*low3=p2+1`, `low3=(p2+1)/10`; hence p2=y+9 and low3=1. These are exactly the six growing rows. High3 remains the actual bounded carry; neither of its values is discarded.

## Complete row table

Low denotes carry1,carry2,carry3. High denotes carry(L-1),carry(L-2),carry(L-3). In a growing row, b is the actual high3 carry with b<=1, and the complete quotient laws remain operative.

| Mode | Emitted prefix | Source prefix | Low ports | High ports |
| --- | --- | --- | --- | --- |
| nongrowing | [4,3,5] | [2,1,12] | (0,0,1) | (0,1,1) |
| nongrowing | [4,3,8] | [2,1,14] | (0,0,1) | (0,1,0) |
| nongrowing | [4,2,1] | [2,1,0] | (0,0,0) | (0,0,1) |
| nongrowing | [4,2,3] | [2,1,1] | (0,0,0) | (0,0,1) |
| nongrowing | [4,2,2] | [2,1,1] | (0,0,0) | (0,0,0) |
| nongrowing | [4,2,4] | [2,1,2] | (0,0,0) | (0,0,0) |
| nongrowing | [4,4,6] | [2,2,3] | (0,0,0) | (0,0,0) |
| nongrowing | [4,4,8] | [2,2,4] | (0,0,0) | (0,0,0) |
| growing | [4,4,6] | [13,0,6] | (1,0,0) | (0,0,b) |
| growing | [4,4,6] | [13,0,15] | (1,0,1) | (0,1,b) |
| growing | [4,4,8] | [13,0,8] | (1,0,0) | (0,0,b) |
| growing | [4,4,8] | [13,0,17] | (1,0,1) | (0,1,b) |
| growing | [4,4,6] | [13,9,15] | (1,1,1) | (1,1,b) |
| growing | [4,4,8] | [13,9,17] | (1,1,1) | (1,1,b) |

This is a specification of the proved predicate arms, not a whole-word census or a claim that each arm occurs on the original196 orbit.

## Deriving width4

Assume width3 after completing both mode classifications. Admissible symmetry gives p0=p2. Every growing third differs from head13. Every nongrowing third differs from head2 except source [2,1,2]. In that remaining row, the actual center is p1=1, while Admissible central parity gives p1%2=0. Therefore width3 is impossible. The caller's width premise remains3; the fit4 bound is a conclusion.

No ordinary column3 emission is used in this argument, and no width4 premise is smuggled into an earlier call.

## Reuse, ownership, and the separate thirteen queries

The inspected nearby public classifiers are phase-specific: `phase63_head9_preimage` requires `Accept f5 P (9::T)`, and `caps_phase48_b_fourteen_forces_head_nine` requires the fixed `capsB` history and phase48 B14 prefix. Neither is an ordinary incoming theorem for the eight present head4 targets. This is a bounded interface comparison, not a repository-wide absence claim.

The existing head8 classifier supplied a proof-organization pattern and exact Foundation call syntax. Its private scalar proofs are not imported or called. Root's independent head8 review is separately referenced, not counted as a new review of this source.

Root owns the reserved thirteen fixed-tree queries. The authenticated separate full0 packet `ef587447be0571a8df96c77698cdb6d7fca3bc32` reports all thirteen positive and therefore prunes no row. This module does not import that query module, execute a lookup, or assert membership. A later original-history consumer may retain its genuine original membership independently.

PI supplied only a bounded symbolic corroboration of the growing second split and the temporary second3 contradiction. That corroboration is not a complete source review, a table review, or native proof credit.

## Source conservation and verification boundary

The saved WIP source contains all definitions, CarryLaws, and the first private helpers. The selected source is exactly one append-before-end operation adding the physical row transports, the width argument, and the public theorem. The construction record reproduces both complete source identities forward and backward.

The module retains default heartbeat, recursion, and instance-search limits; only autoImplicit=false and Elab.async=false are set. Scalar steps are separated into private declarations. No native_decide, new axiom, suppressed error, native execution, original proof rebuild, or original endpoint request occurred. The full6 imported audit supplies every argument in order and uses the qualified axiom query.

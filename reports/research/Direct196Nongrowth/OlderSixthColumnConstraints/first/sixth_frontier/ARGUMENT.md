# First OlderForks branch: sixth-column refinement

## Exact scope and provenance

This is a source-only Lean candidate with two public endpoints, of 14 and 12 arguments.
It imports only the accepted Foundation module. No native run, admission, provider-original acquisition,
controller construction, or ref action is part of this packet.

The accepted actual OlderForks record supplies, on its first branch, a SAME growing predecessor J
with J width at least 9, H width J+1, and J's five-column prefix in
ElevenOlderIncomingBranches.growthSources. The exact clocks are [1,0,0,1,1,1] for J,H,G,F,A,E.
With the separate retained guard r=6, the correlated accepted tables select:
H=[4,11,15,10,11], G=[9,3,12,2,4], F=[18,7,4,5,8].
The future guards G4=4 and F4=8 are essential inputs to the first new endpoint.
No claim here applies after dropping either guard.

Accepted source contexts are included in full:
- ActualElevenOlderIncomingForks, source d067bee0694afb3281454df90e9d1fd12998c798.
- ElevenOlderIncomingBranches, source 0f613a52ffc57ebf6aad482574c000b8d365b7fd.
- ActualElevenTwoRankRefinedClock00111, with its correlated quadruple table.
- Foundation source 8a865176625283648a8a20dd2411ed77670eb0a2.

The bounded existing-source comparison inspected the complete 31-module OlderForks closure.
It found the exact five-column predecessor and future tables, but no public endpoint already
asserting the new sixth-column bounds below. This is a bounded lookup, not a claim about all repositories.

The sole new private nongrowing_pair helper has the same literal declaration and proof as the
already frozen backward leaf aad299f44891cd1d43a17f5b86b105f9aa3f2312. It expands Foundation
nextColumns/output/backOutput only. That source-only leaf is not imported or treated as accepted.
All other proof steps use public Foundation column_equation, back_column_equation,
next_column_overflow_interior, carry_bounded, backCarry_bounded, and output_bounded.

## Nongrowing H -> G -> F consequence

Write low_q(i)=carry q i and back_q(i)=carry q(width-i).
The h3=10 and h4=11 equations give low_H(4)=low_H(5)=1.
At column4, G4=4 forces back_H(5)=1.
The g3=2 and g4=4 equations give low_G(4)=low_G(5)=0.
At the SAME column4, F4=8 forces back_G(5)=0.

At column5 these actual equations give:
- 9 <= H5 <= 14 and G5 <= 9;
- low_H(6)=1 and low_G(6)=0;
- G5+19 = 2*H5+back_H(6);
- F5 = 2*G5+back_G(6).

Both back_H(6) and back_G(6) are the actual bounded carries, not independent premises.
The full endpoint also retains the displayed column4/5/6 carry values.

The two following implications are conclusion-side only:
- F5=6 implies H5=11, G5=3, back_H(6)=0, back_G(6)=0.
- F5=15 implies H5=13, G5=7, back_H(6)=0, back_G(6)=1.

The full24 OlderForks contract assumes only the current first five columns.
It does not itself supply F5 in {6,15}. No sixth current-prefix premise is promoted here.
Root separately owns the joint current D5=14 future restriction.

## SAME growing predecessor J -> H

The accepted growthSources table supplies J3 in {2,11} and J4 in {9,18}.
The second endpoint takes those two exact projections, H4=11, and the preceding H5 bounds.
Its actual growing column4 equation forces low_J(5)=back_J(4), equal to 0 for J4=9 and 1 for J4=18.

The complete sixth-column alternatives are:
1. J5<=5, H5=J5+9, low_J(6)=0, back_J(5)=0.
2. J4=18, J5=9, H5=9, low_J(6)=back_J(5)=back_J(6)=1.
3. J4=18, 10<=J5<=14, H5=J5, low_J(6)=back_J(5)=1.

In the first and third arms, back_J(6) is not silently fixed.
The J5=9 wrap is retained. The endpoint also gives:
H5=11 -> J5=2 or11, and H5=13 -> J5=4 or13.

Combining the conclusion-side F5 cases yields:
- F5=6: (J4,J5,H5,G5) is (9,2,11,3), (18,2,11,3), or (18,11,11,3).
- F5=15: the corresponding rows are (9,4,13,7), (18,4,13,7), or (18,13,13,7).

## What remains unresolved

There is no sixth-column contradiction for this first branch.
The necessary-prefix DATA calculation ranges only the 12 accepted J prefixes, one sixth coefficient,
and three endpoint carry bits. It checks 1,824 candidates and retains 744 local assignments.
All H5 values 9 through14 survive; J5 ranges over0..5 and9..14.
The conditional F5=6 and F5=15 slices each retain40 assignments.

These are necessary-prefix assignments. The calculation omits actual central reflection/width
collisions and earlier orbit ancestry, and does not claim any whole history or actual196 occurrence.
The six previously frozen first-branch conditional models have H5=11/G5=3/F5=6,
consistent with the new forward consequence; their previously found older-history obstruction
is not repaired or contradicted by this local calculation.

The missing next invariant would have to rule out the surviving SAME J6/carry/central continuations
or supply a later/earlier accepted restriction that conflicts with one of these actual branches.
The new Lean candidate proves universal conditional consequences from admissibility and exact
same-row relations; its finite DATA calculation is only an author check, not a proof of arbitrary-width exclusion.

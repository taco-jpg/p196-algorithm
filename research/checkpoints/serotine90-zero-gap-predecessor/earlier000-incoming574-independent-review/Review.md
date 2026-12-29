# Independent incoming574 review

Status: scalar derivation and JavaScript diagnostics; new Lean diagnostics SOURCE_ONLY_UNCOMPILED. No universal classification was authored here; Root179 owns it. Native invocations:0.

## Concrete correction

The proposed growth branches [13,12,1] and [13,12,10] have the wrong head.
Accepted Foundation next_column_overflow_outer gives
  nextColumns q L 0 + 10*carry q 1 = q 0 + 1,
and carry q 1 = q 0/10.
If q0=13 and growth=1, the emitted outer pair is4, not5.

The corrected classification is:
- no growth: [2,13,11], low carries [0,1,1], back carries [1,1,1];
- growth: [14,2,2], [14,2,11], [14,11,2], [14,11,11].

Let li=carry q i, Bi=carry q (L-i), g=B0. Growth forces q0=14,l1=1.
Then q1=2+9*B1 and l2=B1; q2=2+9*B2 and l3=B2.
B3 is not fixed by these three emission equations, only bounded by1.
For no growth all three Bi are1.

## Explicit scalar equations

All coefficients are <=18, all ports are <=1, l0=0.
l1=a/10; l2=(b+l1)/10; l3=(c+l2)/10.
g=(a+B1)/10; B1=(b+B2)/10; B2=(c+B3)/10.

No-growth emissions:
[ a%10+(a+B1)%10,
  (b+l1)%10+(b+B2)%10,
  (c+l2)%10+(c+B3)%10 ] = [5,7,4].

Growth emissions:
[ a%10+1,
  (b+l1)%10+(a+B1)%10,
  (c+l2)%10+(b+B2)%10 ] = [5,7,4].

Exact finite JavaScript enumeration of those equations yields one flat port tuple
and eight growing port tuples (two B3 values for each of four source prefixes).
This is computational evidence, not a Lean-verified universal theorem.

## Width and carry-end collisions

For source widthL>=3:
- L=3 is impossible by symmetry q0=q2 in every scalar branch.
- L=4 admits only growing [14,2,2] or [14,11,11], because q1=q2.
  Here B3=l1=1, B2=l2, B1=l3.
- L=5 admits only growing [14,2,2] or [14,11,2].
  The middle coefficient q2 must be even, excluding q2=11.
  Here B3=l2 and B2=l3.
- L=6: B3=l3. All five corrected prefixes are realizable.

Consequently flat[2,13,11] needsL>=6; growing[14,2,11] needsL>=6;
growing[14,11,2] needsL>=5; the two equal-inner growing branches can occur atL=4.
These are reviewed mathematical implications; universal Lean formalization remains Root-owned.
Finite exhaustive full symmetric/admissible rows atL=3..6 agree with them.
The target width is at least5: target widths3 or4 contradict symmetry of[5,7,4].

## Literal physical diagnostics

196541 ->342232, width6->6, source[2,13,11].
9115 ->14234, width4->5, source[14,2,2].
916515 ->1432134, width6->7, source[14,2,11].
96155 ->151324, width5->6, source[14,11,2].
9655 ->15224, width4->5, source[14,11,11].

Every target has pair prefix[5,7,4]. The new Lean diagnostic module gives each source
and target canonical numeral, actual Lychrel196.step equality, exact growth,
all first-three low/back carries, and every active nextColumns-to-target-pair equality.
It also records the head13 mismatch and the two corrected prefixes absent from the
original proposed growth list. These literals do not assert orbit196 membership.

Source:3100153042a43338ed3e521dbeabbc3cc6e6e4fb.
Full imported audit:e686c394e964b36f1d92d7c2e0391f1b32324c71.
Seven closed public endpoints; arithmetic uses decide; no sorry/admit/native_decide/custom axioms.
Uncompiled. This diagnostic source is not part of the three-target continuation CI scope.

## Bounded duplicate search and reusable suppliers

No exact574 classification was found in bounded default-branch searches for spaced
and unspaced proposed/corrected prefixes, FiveSevenFour, five_seven_four_predecessor,
five_seven_four, two_thirteen, and fourteen_eleven. This is not a global absence claim.

The closest retrieved source is857e5ee638bda6634454cb8276769d4abd508307,
namespaceActual196TwoFourteenOuterAncestry. Its theorems
five_seven_fourteen_growing_impossible, five_seven_fourteen_nongrowing_source, and
actual_five_seven_fourteen_impossible target[5,7,14], not[5,7,4].
Its actual_two_thirteen_even_large_impossible only covers[2,13,14+2*a] for a<2,
not[2,13,11]. Existing five_seven_nine_nongrowing_source targets[5,7,9].

Existing generic helper:
Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance,
sourceb074a509c085e951b92e16d328cd078e86df54cb.
Its contract gives a=B+9*z and carry a p=z from previous source A+9*p,
emitted A+B, and the precise reverse ports.
For574 use (A,B,p)=(5,2,1), then(2,2,B1).
The older source header says strict compilation pending; exact accepted-object binding
must use the existing provider receipt. This review did not compile or replay it.

The accepted physical identities used in the review come from Foundation
8a865176625283648a8a20dd2411ed77670eb0a2:
next_column_overflow_outer, folded_carry_transition,
folded_emission_no_overflow, folded_emission_overflow, folded_delay_update.
Previous exact10149 supplierd7a6e65390554fa0c9570c724320399ecabaf276 was also read.

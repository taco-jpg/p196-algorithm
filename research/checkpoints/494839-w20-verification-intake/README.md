# Source-only second-coefficient contingency for the pending finite gate

Status: COMPLETE DRAFT; no compiler, kernel replay, finite census, or runtime
benchmark was run in this lane. The still-running c479 gate was not cancelled,
modified, or duplicated. If that gate passes, its accepted proof is reused.

## Exact source binding

Original c479 PrefixWindow45:
3c80d653b7de6391fc85e395b9c56c25c4807584fb584276161e798a77097d12
Git blob c784949c725b1b9cf1ed47479e3fc56bda45e789.

Draft:
1ef5db796cb9c370450a8dada4a31ad06468904dfe9cd3c80e2fa6376b745735.

The exact original file is saved under original/. contingency.patch records
the complete change. SOURCE_INVARIANTS.json verifies the following source
equalities, without evaluating any finite mathematical predicate:

- All five unrestricted checked45_4/checked45_9/checked46_9/checked47_13/
  checked48_7 statements remain byte-identical.
- The ten retained fixed-second-coefficient check bodies remain byte-identical.
- The entire original tail beginning at checked49_10, including every public
  backward theorem and final table theorem, remains byte-identical.
- All definitions, tables, bounds and output helpers before the former large
  checks are unchanged. The only additional import is the established Tail.

Thus no source domain, accepted-checker guard, target-domain premise, public
statement, or table was narrowed by assumption.

## Exact strategy

Write the four-coefficient source as [h,a,b,d], with original inward c.
Define r=(norm [d,b] c).2, the ACTUAL carry after the deeper reversed suffix.
The existing norm_carry_le_one proves r<=1 from the original Fin bounds.

The first two entries of observedNext on [h,a,b,d] with c agree definitionally
with the relevant entries of observedNext on [h,a] with r. At phase48 the
moving crop is retained, so the new destination head is raw source cell1.
The original full high exit is also the same as
(norm [h,a].reverse r).2.

Five small Fin19 x Fin2 implications classify a using exact Spec definitions:

phase/head | actual consequences retained | possible a
45/4 | next head9 and next second11 or15 |5,7
45/9 | next head9 and next second11 or15 |5,7
46/9 | original high exit; next second1 or5 |11,15
47/13 | next head7 and next second3 or12 |1,5
48/7 | moving next head10 |3,12

The needed next-head/second facts are checked directly on the unchanged target
lists. The large b,d,c checks are then needed only for these ten selected a
values. All omitted a values are excluded by the small implications rather
than omitted from the unrestricted theorem.

## Phase45 guard caution

The next-head equation is essential for the head4 source. Knowing only that
the successor second is11 or15 does not suffice: a=15,r=1 can meet second11
while giving the wrong next head. The draft explicitly retains next head9
from domain46 in both phase45 classifiers.

## Elementary equations underlying the finite implications

For the two observed source coefficients h,a, let L=leftLow t(cut t),
r be the actual deeper reverse carry, and q=(a+r)/10. The high exit is
(h+q)/10. The low carry into a is (h+L)/10.

On clock-zero rows, the first raw coefficient is
(h+L)%10 + (h+q)%10,
and the second is
(a+(h+L)/10)%10 + (a+r)%10.

On clock-one rows, the second raw coefficient is
(a+(h+L)/10)%10 + (h+q)%10.
For phase48 this is precisely the destination head after the original crop.

The Lean classifiers evaluate the original observedNext and norm expressions;
these explanatory equations do not replace their physical definitions.

## Proof-size scope

Five original second-coefficient families had19 separate722-case blocks:
95 blocks and68590 large valuations.

The draft keeps ten such blocks:
10 blocks and7220 large valuations.

The five small classification implications cover190 a/r valuations in total.
Four simple target-table projections inspect227 already listed rows.
The unchanged phase49..52 checks are outside this reduction.

These are static counts of the proposed proof obligations, not measured time
or memory improvements. No performance or acceptance claim is made.

## Established dependency reuse

The only new imported endpoint is W20ScalarT240.norm_carry_le_one from
P196.W20ScalarT240.Tail, pinned at c479 Git blob
97668da27ed54afada5cd9f98cce6cf5fdbc9d4f.
It is the public alias of the already proved carry bound; the normalizer is
not reproved.

No cap witness, global cap exclusion, SAT/UNSAT result, or P196 verdict follows
from this source-only contingency.

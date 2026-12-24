import P196.Actual196NongrowthAdjacency.OuterFiveAncestry

/-!
CONSUMER AND AUDIT STATUS: UNCOMPILED. No native execution is claimed.
Intended source blob: b4b23561c94cccebf9c762316f6fbd1a9e9207f0.
Intended source SHA256:
d1aeadabeadc7a21a65795d4074ec44b581f2465378e72a9148d6022c6598d40.
All seven public endpoint types expand the local five-column predicate.

Researcher91's physical OuterOneSupport dependency is ACCEPTED:
source commit 82a083ab7cb779fa4b696443a3ce7a400f2f8880;
evidence commit d73dd02ccedee7929d450b3683e6ece5d17a0a2b;
reports/research/Serotine91OuterOneSupport/51667802971_1.
Physical source SHA256:
f335cfa1484f25fec2423bea2e6e7814a1928a885ad43a283dddbc9596ed2d78.
Physical object SHA256:
8531ce0a65c054957643da735060fec6f2650e47c6e76e5f51b300591d806afa.
Dependency acceptance does not verify this consumer or this audit.
-/

namespace P196.Actual196NongrowthAdjacency.OuterFiveAncestryAudit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open CarryHistory DecimalPrefixObstruction
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.OuterFiveAncestry.first_inverse :
  ∀ (q : Nat → Nat) (L : Nat) (_ha : Admissible L q)
    (_hp : 5 ≤ nextWidth q L ∧
      nextColumns q L 0 = 4 ∧ nextColumns q L 1 = 14 ∧ nextColumns q L 2 = 12 ∧ nextColumns q L 3 = 3 ∧ nextColumns q L 4 = 5),
    carry q L = 0 ∧ (5 ≤ L ∧
      q 0 = 2 ∧ q 1 = 7 ∧ q 2 = 6 ∧ q 3 = 1 ∧ q 4 = 12))
#print axioms P196.Actual196NongrowthAdjacency.OuterFiveAncestry.first_inverse

#check (P196.Actual196NongrowthAdjacency.OuterFiveAncestry.second_inverse :
  ∀ (q : Nat → Nat) (L : Nat) (_ha : Admissible L q)
    (_hp : 5 ≤ nextWidth q L ∧
      nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 7 ∧ nextColumns q L 2 = 6 ∧ nextColumns q L 3 = 1 ∧ nextColumns q L 4 = 12),
    carry q L = 0 ∧ (5 ≤ L ∧
      q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 13 ∧ q 3 = 0 ∧ q 4 = 6))
#print axioms P196.Actual196NongrowthAdjacency.OuterFiveAncestry.second_inverse

#check (P196.Actual196NongrowthAdjacency.OuterFiveAncestry.no_outer_five_at_third_step :
  ∀ (q : Nat → Nat) (L : Nat) (_ha : Admissible L q),
    ¬ (5 ≤ (iterPairs q L 3).1 ∧
      (iterPairs q L 3).2 0 = 4 ∧ (iterPairs q L 3).2 1 = 14 ∧ (iterPairs q L 3).2 2 = 12 ∧ (iterPairs q L 3).2 3 = 3 ∧ (iterPairs q L 3).2 4 = 5))
#print axioms P196.Actual196NongrowthAdjacency.OuterFiveAncestry.no_outer_five_at_third_step

#check (P196.Actual196NongrowthAdjacency.OuterFiveAncestry.no_predecessor_r_width11 :
  ∀ (q : Nat → Nat) (L : Nat) (_ha : Admissible L q)
    (_hw : nextWidth q L = 11)
    (_hp : 5 ≤ nextWidth q L ∧
      nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 7 ∧ nextColumns q L 2 = 6 ∧ nextColumns q L 3 = 1 ∧ nextColumns q L 4 = 12)
    (_hmid : nextColumns q L 5 = 18), False)
#print axioms P196.Actual196NongrowthAdjacency.OuterFiveAncestry.no_predecessor_r_width11

#check (P196.Actual196NongrowthAdjacency.OuterFiveAncestry.numeric_third_step_no_outer_five :
  ∀ (n : Nat) (_hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n 3) d L),
    ¬ (5 ≤ L ∧
      columnSum d L 0 = 4 ∧ columnSum d L 1 = 14 ∧ columnSum d L 2 = 12 ∧ columnSum d L 3 = 3 ∧ columnSum d L 4 = 5))
#print axioms P196.Actual196NongrowthAdjacency.OuterFiveAncestry.numeric_third_step_no_outer_five

#check (P196.Actual196NongrowthAdjacency.OuterFiveAncestry.numeric_after_three_no_outer_five :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (_hd : Canonical (orbit n t) d L),
    ¬ (5 ≤ L ∧
      columnSum d L 0 = 4 ∧ columnSum d L 1 = 14 ∧ columnSum d L 2 = 12 ∧ columnSum d L 3 = 3 ∧ columnSum d L 4 = 5))
#print axioms P196.Actual196NongrowthAdjacency.OuterFiveAncestry.numeric_after_three_no_outer_five

#check (P196.Actual196NongrowthAdjacency.OuterFiveAncestry.actual196_after_three_no_outer_five :
  ∀ (t : Nat) (_ht : 3 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L),
    ¬ (5 ≤ L ∧
      columnSum d L 0 = 4 ∧ columnSum d L 1 = 14 ∧ columnSum d L 2 = 12 ∧ columnSum d L 3 = 3 ∧ columnSum d L 4 = 5))
#print axioms P196.Actual196NongrowthAdjacency.OuterFiveAncestry.actual196_after_three_no_outer_five

end P196.Actual196NongrowthAdjacency.OuterFiveAncestryAudit

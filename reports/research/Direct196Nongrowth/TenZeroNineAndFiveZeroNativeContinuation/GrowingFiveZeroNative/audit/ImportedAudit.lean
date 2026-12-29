import P196.Direct196Nongrowth.GrowingFiveZeroExclusion

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
  DecimalZeroGap
open Direct196Nongrowth.GrowingFiveZeroExclusion

example (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 2 ≤ L)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 0) :
    carry q L = 0 := by
  exact five_zero_output_nongrowing q L hq hL h0 h1

example (n t : Nat) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L)
    (hL : 2 ≤ L)
    (h0 : columnSum l L 0 = 5) (h1 : columnSum l L 1 = 0) :
    3 ≤ L ∧ 3 ≤ M ∧ carry (columnSum m M) M = 0 ∧ M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) := by
  exact canonical_five_zero_predecessor_nongrowing n t ht m l M L hm hl hL h0 h1

#print axioms Direct196Nongrowth.GrowingFiveZeroExclusion.five_zero_output_nongrowing
#print axioms Direct196Nongrowth.GrowingFiveZeroExclusion.canonical_five_zero_predecessor_nongrowing

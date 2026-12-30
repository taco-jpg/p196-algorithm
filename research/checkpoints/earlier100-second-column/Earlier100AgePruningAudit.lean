import P196.Direct196Nongrowth.Earlier100AgePruning

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100AgePruning
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hN : 2 ≤ N)
    (hHead : nextColumns q N 0 = 5) : nextColumns q N 1 ≤ 17 :=
  physical_head_five_second_le_seventeen q N ha hN hHead

example (n t L : Nat) (d : Nat → Nat)
    (hn : 0 < n) (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit n t) d L) (hHead : columnSum d L 0 = 11) :
    columnSum d L 1 ≤ 15 :=
  numeric_after_two_head_eleven_second_le_fifteen n t L d hn ht hL hd hHead

example (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 11)
    (hcU : carry (columnSum p L) L = 1)
    (hcV : carry (nextColumns (columnSum p L) L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0)
    (hG : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    (u 1 = 7 ∨ u 1 = 8) ∧
    v 0 = 2 ∧ r 0 = 5 ∧ carry v L = 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) :=
  actual196100_source_second_seven_or_eight T L W p g hT hp hg hL hu0 hcU hcV hcR hG

#print axioms physical_head_five_second_le_seventeen
#print axioms numeric_after_two_head_eleven_second_le_fifteen
#print axioms actual196100_source_second_seven_or_eight

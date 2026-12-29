import P196.Direct196Nongrowth.Earlier100Actual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100Actual196
set_option autoImplicit false
set_option Elab.async false

example (T L W : Nat) (p g : Nat → Nat)
    (hT : 6 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 2 ≤ L) (hu0 : columnSum p L 0 = 11)
    (hcU : carry (columnSum p L) L = 1)
    (hcV : carry (nextColumns (columnSum p L) L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0)
    (hG : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    v 0 = 2 ∧ r 0 = 5 ∧ carry v L = 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) :=
  actual196100_second_profiles T L W p g hT hp hg hL hu0 hcU hcV hcR hG

#print axioms actual196100_second_profiles

import P196.Direct196Nongrowth.Earlier010Actual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier010SecondColumn
open P196.Direct196Nongrowth.Earlier010Actual196
set_option autoImplicit false
set_option Elab.async false

example
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 6 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 2 ≤ L) (hu0 : columnSum p L 0 = 7)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 1)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) (L + 1) = 0)
    (hG : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v L
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    (v 0 = 14 ∧ r 0 = 5 ∧
      carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u (L - 1) = 0 ∧
      carry v 1 = 1 ∧ carry r 1 = 0 ∧
      carry v 2 = (v 1 + 1) / 10 ∧
      carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 ∧
      carry r 2 = r 1 / 10 ∧
      carry r L = (r 1 + carry r (L - 1)) / 10 ∧
      SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
        (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1))) ∧
    (4 ≤ r 1 ∧ r 1 ≤ 14 ∧
      ((v 1 ≤ 8 ∧ r 1 = v 1 + 5) ∨
        (v 1 = 9 ∧ r 1 = 4 + carry v (L - 2)) ∨
        (10 ≤ v 1 ∧ r 1 + 4 = v 1))) ∧
    (columnSum g W 0 = 10 →
      8 ≤ columnSum g W 1 ∧ columnSum g W 1 ≤ 18) ∧
    (columnSum g W 0 = 11 → columnSum g W 1 ≤ 9) ∧
    (columnSum g W 0 = 10 → columnSum g W 1 = 9 →
      u 1 = 4 ∧ v 1 = 9 ∧ r 1 = 4 ∧
      carry u (L - 2) = 1 ∧ carry v (L - 2) = 0 ∧
      carry r (L - 1) = 1 ∧
      carry v 2 = 1 ∧ carry v (L - 1) = 0 ∧ carry r 2 = 0) :=
  actual196010_second_profiles T L W p g hT hp hg hL hu0 hcU hcV hcR hG

#print axioms P196.Direct196Nongrowth.Earlier010Actual196.actual196010_second_profiles

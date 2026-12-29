import P196.Direct196Nongrowth.Earlier000TenOneSixSeventhPhysical
open DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hU5 : u 5 = 10) (hV5 : nextColumns u L 5 = 1)
    (hR5 : nextColumns (nextColumns u L) L 5 = 3)
    (hUB6 : carry u (L - 6) = 0)
    (hVB6 : carry (nextColumns u L) (L - 6) = 1)
    (hRB6 : carry (nextColumns (nextColumns u L) L) (L - 6) = 0)
    (hG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = 0 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 6 = 1 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 6 = 10) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((g 6 = 0 ∨ g 6 = 1) ∧ u 6 = 4 ∧ v 6 = 10 ∧ r 6 = 0 ∧
      carry u (L - 7) = 1 ∧ carry v (L - 7) = 0 ∧ carry r (L - 7) = g 6) ∨
    (g 6 = 10 ∧ u 6 = 5 ∧ v 6 = 12 ∧ r 6 = 5 ∧
      carry u (L - 7) = 1 ∧ carry v (L - 7) = 1 ∧ carry r (L - 7) = 0) := by
  exact P196.Direct196Nongrowth.Earlier000TenOneSixSeventhPhysical.physical_six_matched_next_rows
    u L hu hL hcU hcV hcR hU5 hV5 hR5 hUB6 hVB6 hRB6 hG6

#print axioms P196.Direct196Nongrowth.Earlier000TenOneSixSeventhPhysical.physical_six_matched_next_rows

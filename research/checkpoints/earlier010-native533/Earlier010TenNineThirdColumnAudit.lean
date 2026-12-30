import P196.Direct196Nongrowth.Earlier010TenNineThirdColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier010SecondColumn
open P196.Direct196Nongrowth.Earlier010TenNineThirdColumn

set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0 = 7)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 1)
    (hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0)
    (hG0 : nextColumns (nextColumns (nextColumns u L) L) (L + 1) 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) (L + 1) 1 = 9) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r (L + 1)
    (v 0 = 14 ∧ r 0 = 5 ∧
      carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u (L - 1) = 0 ∧
      carry v 1 = 1 ∧ carry r 1 = 0 ∧
      carry v 2 = (v 1 + 1) / 10 ∧
      carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 ∧
      carry r 2 = r 1 / 10 ∧
      carry r L = (r 1 + carry r (L - 1)) / 10 ∧
      SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
        (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1))) ∧
    ThirdProfiles (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 2)) :=
  physical010_ten_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG0 hG1

example
    (a y z w b e j : Nat) (hP : ThirdProfiles a y z w b e j) :
    9 ≤ a ∧ a ≤ 14 ∧ w ≤ 17 ∧
    (((a = 9 ∨ a = 14) ∧ b = 1 ∧ y = 9 ∧ z = 9 ∧
        w = 9 ∧ e = 0 ∧ j = 1) ∨
      (10 ≤ a ∧ a ≤ 14 ∧ y ≤ 8 ∧
        y + 20 = 2 * a + b ∧ z = y + 10 ∧ w = 2 * y + j)) :=
  third_profile_bounds a y z w b e j hP

#print axioms physical010_ten_nine_third_profiles
#print axioms third_profile_bounds

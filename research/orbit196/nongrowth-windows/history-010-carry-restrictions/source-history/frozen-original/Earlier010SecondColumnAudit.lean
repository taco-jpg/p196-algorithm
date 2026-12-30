import P196.Direct196Nongrowth.Earlier010SecondColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier010SecondColumn

set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 7)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 1)
    (hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) (L + 1) 0 = 10 ∨
      nextColumns (nextColumns (nextColumns u L) L) (L + 1) 0 = 11) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r (L + 1)
    v 0 = 14 ∧ r 0 = 5 ∧
    carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u (L - 1) = 0 ∧
    carry v 1 = 1 ∧ carry r 1 = 0 ∧
    carry v 2 = (v 1 + 1) / 10 ∧
    carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 ∧
    carry r 2 = r 1 / 10 ∧
    carry r L = (r 1 + carry r (L - 1)) / 10 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) :=
  physical010_second_profiles u L hu hL hu0 hcU hcV hcR hG

example
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j) :
    4 ≤ z ∧ z ≤ 14 ∧
    ((y ≤ 8 ∧ z = y + 5) ∨
      (y = 9 ∧ z = 4 + k) ∨
      (10 ≤ y ∧ z + 4 = y)) :=
  middle_profile x y z a w b k j hP

example
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j) (ha : a = 10) :
    8 ≤ w ∧ w ≤ 18 :=
  ten_profile x y z a w b k j hP ha

example
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j) (ha : a = 11) :
    w ≤ 9 :=
  eleven_profile x y z a w b k j hP ha

example
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j)
    (ha : a = 10) (hw : w = 9) :
    x = 4 ∧ y = 9 ∧ z = 4 ∧ b = 1 ∧ k = 0 ∧ j = 1 ∧
    (y + 1) / 10 = 1 ∧ (y + k) / 10 = 0 ∧ z / 10 = 0 :=
  ten_nine_profile x y z a w b k j hP ha hw

#print axioms P196.Direct196Nongrowth.Earlier010SecondColumn.physical010_second_profiles
#print axioms P196.Direct196Nongrowth.Earlier010SecondColumn.middle_profile
#print axioms P196.Direct196Nongrowth.Earlier010SecondColumn.ten_profile
#print axioms P196.Direct196Nongrowth.Earlier010SecondColumn.eleven_profile
#print axioms P196.Direct196Nongrowth.Earlier010SecondColumn.ten_nine_profile

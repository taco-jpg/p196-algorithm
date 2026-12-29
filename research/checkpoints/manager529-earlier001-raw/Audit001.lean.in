import P196.Direct196Nongrowth.Earlier001SecondColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier001SecondColumn
set_option autoImplicit false
set_option Elab.async false

#print axioms P196.Direct196Nongrowth.Earlier001SecondColumn.SecondProfiles
#print axioms P196.Direct196Nongrowth.Earlier001SecondColumn.physical001_second_profiles
#print axioms P196.Direct196Nongrowth.Earlier001SecondColumn.profile_bounds
#print axioms P196.Direct196Nongrowth.Earlier001SecondColumn.profile_after_head_exclusions
#print axioms P196.Direct196Nongrowth.Earlier001SecondColumn.nine_profile

example (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 2)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 1)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)):=
  P196.Direct196Nongrowth.Earlier001SecondColumn.physical001_second_profiles u L hu hL hu0 hcU hcV hcR hG

example (a b c z h k j : Nat)
    (hP : SecondProfiles a b c z h k j) :
    (a = 4 ∨ a = 7 ∨ a = 8 ∨ a = 9) ∧ (z ≤ 7 ∨ z = 9):=
  P196.Direct196Nongrowth.Earlier001SecondColumn.profile_bounds a b c z h k j hP

example (a b c z h k j : Nat)
    (hP : SecondProfiles a b c z h k j) (hn2 : z ≠ 2) (hn7 : z ≠ 7) :
    z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 9:=
  P196.Direct196Nongrowth.Earlier001SecondColumn.profile_after_head_exclusions a b c z h k j hP hn2 hn7

example (a b c z h k j : Nat)
    (hP : SecondProfiles a b c z h k j) (hz : z = 9) :
    c = 9 ∧ k = 1 ∧ j = 1 ∧
    ((a = 4 ∧ b = 9 ∧ h = 1) ∨ (a = 7 ∧ b = 14 ∧ h = 0)):=
  P196.Direct196Nongrowth.Earlier001SecondColumn.nine_profile a b c z h k j hP hz

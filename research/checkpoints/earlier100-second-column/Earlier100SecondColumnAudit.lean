import P196.Direct196Nongrowth.Earlier100SecondColumn

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.Earlier100SecondColumn
set_option autoImplicit false
set_option Elab.async false

example (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 11)
    (hcU : carry u L = 1)
    (hcV : carry (nextColumns u L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns u L) (L + 1)) (L + 1) = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 = 10 ∨
      nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 = 11) :
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    let g := nextColumns r (L + 1)
    v 0 = 2 ∧ r 0 = 5 ∧ carry v L = 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) :=
  physical100_second_profiles u L hu hL hu0 hcU hcV hcR hG

example (a b c g z h k j : Nat)
    (hP : SecondProfiles a b c g z h k j) (hg : g = 11) :
    (a = 7 ∨ a = 16) ∧ b = 9 ∧ c = 9 ∧ z = 9 ∧ k = 1 ∧ j = 1 :=
  eleven_profile a b c g z h k j hP hg

example (a b c g z h k j : Nat)
    (hP : SecondProfiles a b c g z h k j) (hg : g = 10) :
    z ≤ 7 ∨ z = 18 := ten_profile a b c g z h k j hP hg

example (a b c g z h k j : Nat)
    (hP : SecondProfiles a b c g z h k j) (hg : g = 10)
    (hn2 : z ≠ 2) (hn7 : z ≠ 7) :
    z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 18 :=
  ten_profile_after_head_exclusions a b c g z h k j hP hg hn2 hn7

#print axioms physical100_second_profiles
#print axioms eleven_profile
#print axioms ten_profile
#print axioms ten_profile_after_head_exclusions

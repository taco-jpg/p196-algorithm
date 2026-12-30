import P196.Direct196Nongrowth.Earlier001NineThirdColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier001SecondColumn
open P196.Direct196Nongrowth.Earlier001NineThirdColumn
set_option autoImplicit false
set_option Elab.async false

example (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0=2)
    (hcU : carry u L=0)
    (hcV : carry (nextColumns u L) L=0)
    (hcR : carry (nextColumns (nextColumns u L) L) L=1)
    (hG0 : nextColumns (nextColumns (nextColumns u L) L) L 0=10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1=9) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    (
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    ThirdEquations u v r g L ∧ r 1=9 ∧
    carry v (L-2)=1 ∧ carry r (L-2)=1 ∧ g 2≤9 ∧
    ((u 1=4 ∧ v 1=9 ∧ carry v 2=0 ∧ carry u (L-2)=1 ∧
        FourThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=9 ∨ u 2=14 ∨ u 2=17 ∨ u 2=18) ∧ (g 2≤5 ∨ g 2=9)) ∨
     (u 1=7 ∧ v 1=14 ∧ carry v 2=1 ∧ carry u (L-2)=0 ∧
        SevenThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=7 ∨ u 2=8 ∨ u 2=9))) := by
  exact physical001_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG0 hG1

example (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0=2)
    (hcU : carry u L=0)
    (hcV : carry (nextColumns u L) L=0)
    (hcR : carry (nextColumns (nextColumns u L) L) L=1)
    (hG0 : nextColumns (nextColumns (nextColumns u L) L) L 0=10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1=9)
    (hG2 : nextColumns (nextColumns (nextColumns u L) L) L 2=9) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    ThirdEquations u v r g L ∧ r 1=9 ∧
    carry v (L-2)=1 ∧ carry r (L-2)=1 ∧ g 2≤9 ∧
    ((u 1=4 ∧ v 1=9 ∧ carry v 2=0 ∧ carry u (L-2)=1 ∧
        FourThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=9 ∨ u 2=14 ∨ u 2=17 ∨ u 2=18) ∧ (g 2≤5 ∨ g 2=9)) ∨
     (u 1=7 ∧ v 1=14 ∧ carry v 2=1 ∧ carry u (L-2)=0 ∧
        SevenThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=7 ∨ u 2=8 ∨ u 2=9)))) ∧
    r 2=9 ∧ carry r (L-3)=1 ∧
    ((u 1=4 ∧ u 2=9 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=14 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=17 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=1) ∨
     (u 1=7 ∧ u 2=7 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=0)) := by
  exact physical001_nine_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG0 hG1 hG2

#print axioms P196.Direct196Nongrowth.Earlier001NineThirdColumn.FourThirdProfiles
#print axioms P196.Direct196Nongrowth.Earlier001NineThirdColumn.SevenThirdProfiles
#print axioms P196.Direct196Nongrowth.Earlier001NineThirdColumn.ThirdEquations
#print axioms P196.Direct196Nongrowth.Earlier001NineThirdColumn.physical001_nine_third_profiles
#print axioms P196.Direct196Nongrowth.Earlier001NineThirdColumn.physical001_nine_nine_third_profiles

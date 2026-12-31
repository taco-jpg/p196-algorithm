import P196.Actual196TwelveTwelveLowFifthRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TwelveTwelveLowFifthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveTwelveLowFifthRestriction.actual_six_six_selected_growing_predecessor
example
    (t L q r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hq : q<2) (hr : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,6,3+4*q,3+5*r+10*q]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ t-1<t :=
  Actual196TwelveTwelveLowFifthRestriction.actual_six_six_selected_growing_predecessor t L q r d hL hq hr hd hp
#print axioms Actual196TwelveTwelveLowFifthRestriction.actual_six_six_selected_growing_predecessor

#check @Actual196TwelveTwelveLowFifthRestriction.actual_twelve_twelve_low_fifth_restriction
example
    (t L q r D : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hq : q<2) (hr : r<2) (hD : 2≤D) (hDne : D≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[12,12,6+9*q,7+9*r,D]) :
    (q=0 ∧ r=1 ∧ 8≤D) ∨ (q=1 ∧ r=0 ∧ D≤14) :=
  Actual196TwelveTwelveLowFifthRestriction.actual_twelve_twelve_low_fifth_restriction t L q r D d hL hq hr hD hDne hd hp
#print axioms Actual196TwelveTwelveLowFifthRestriction.actual_twelve_twelve_low_fifth_restriction


#check @Actual196TwelveTwelveLowFifthRestriction.actual_six_six_selected_growing_predecessor
#check @Actual196TwelveTwelveLowFifthRestriction.actual_twelve_twelve_low_fifth_restriction

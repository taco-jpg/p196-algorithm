import P196.Actual196FifteenNineTwelveLowerFourthSixAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveSixIncoming
open Actual196FifteenNineTwelveLowerFourthSixAncestor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_sixteen_sixteen_seventeen_four_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,16,17,4,0]) : False := by
  exact @Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_sixteen_sixteen_seventeen_four_zero_impossible t L d hL hd hp
#print axioms Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_sixteen_sixteen_seventeen_four_zero_impossible

#check @Actual196FifteenNineTwelveLowerFourthSixAncestor.refine_lower_fourth_six_ancestor
example
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenNineTwelveSixActualHistory t L 0 d) :
    LowerFourthSixAncestorHistory t L d := by
  exact @Actual196FifteenNineTwelveLowerFourthSixAncestor.refine_lower_fourth_six_ancestor t L d old
#print axioms Actual196FifteenNineTwelveLowerFourthSixAncestor.refine_lower_fourth_six_ancestor

#check @Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_lower_fourth_six_ancestor
example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,9,12,5,10,9]) :
    LowerFourthSixAncestorHistory t L d := by
  exact @Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_lower_fourth_six_ancestor t L d hL hd hp
#print axioms Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_lower_fourth_six_ancestor

#check @Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_sixteen_sixteen_seventeen_four_zero_impossible
#check @Actual196FifteenNineTwelveLowerFourthSixAncestor.refine_lower_fourth_six_ancestor
#check @Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_lower_fourth_six_ancestor

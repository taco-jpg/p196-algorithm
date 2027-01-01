import P196.Actual196FifteenNineTwelveUpperThirdSixthEquality

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveLowerFourthSixAncestor
open Actual196FirstFamilyLowerFourthSixAncestor
open Actual196FifteenNineTwelveUpperThirdSixthEquality

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t L : Nat) (d : Nat → Nat) (old : LowerFourthSixAncestorHistory t L d) :
    UpperThirdSixthEqualHistory t L d := by
  exact refine_upper_third_sixth_equal_history t L d old

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,9,12,5,10,9]) :
    UpperThirdSixthEqualHistory t L d := by
  exact actual_upper_third_sixth_equal_history t L d hL hd hp

example
    (t L T : Nat) (d : Nat → Nat) (old : LowerFourthSixActualHistory t L T d) :
    UpperThirdSixthEqualActualHistory t L T d := by
  exact refine_upper_third_sixth_equal_actual t L T d old

#print axioms Actual196FifteenNineTwelveUpperThirdSixthEquality.refine_upper_third_sixth_equal_history
#print axioms Actual196FifteenNineTwelveUpperThirdSixthEquality.actual_upper_third_sixth_equal_history
#print axioms Actual196FifteenNineTwelveUpperThirdSixthEquality.refine_upper_third_sixth_equal_actual

#check @Actual196FifteenNineTwelveUpperThirdSixthEquality.refine_upper_third_sixth_equal_history
#check @Actual196FifteenNineTwelveUpperThirdSixthEquality.actual_upper_third_sixth_equal_history
#check @Actual196FifteenNineTwelveUpperThirdSixthEquality.refine_upper_third_sixth_equal_actual

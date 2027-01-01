import P196.Actual196FifteenNineTwelveCZeroThreeFlatHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FifteenNineTwelveUpperThirdSixthEquality
open Actual196FifteenNineTwelveCZeroThreeFlatHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_ancestor
example
    (t L : Nat) (d : Nat → Nat) (old : UpperThirdSixthEqualHistory t L d) :
    CZeroThreeFlatAncestorHistory t L d := by
  exact @Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_ancestor t L d old
#print axioms Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_ancestor

#check @Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_actual
example
    (t L T : Nat) (d : Nat → Nat) (old : UpperThirdSixthEqualActualHistory t L T d) :
    CZeroThreeFlatActualHistory t L T d := by
  exact @Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_actual t L T d old
#print axioms Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_actual


#check @Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_ancestor
#check @Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_actual

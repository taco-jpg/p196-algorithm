import P196.Actual196FifteenNineTwelveCZeroVZeroSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveCZeroSeventhHistory
open Actual196FifteenNineTwelveCZeroVZeroSeventhHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSeventhAncestorHistory t L Z d) :
    CZeroVZeroSeventhAncestorHistory t L Z d := by
  exact @Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_ancestor t L Z d old

#check @Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_ancestor
#print Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_ancestor
#print axioms Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_ancestor

example
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSeventhActualHistory t L T d) :
    CZeroVZeroSeventhActualHistory t L T d := by
  exact @Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_actual t L T d old

#check @Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_actual
#print Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_actual
#print axioms Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_actual

#check @Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_ancestor
#check @Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_actual

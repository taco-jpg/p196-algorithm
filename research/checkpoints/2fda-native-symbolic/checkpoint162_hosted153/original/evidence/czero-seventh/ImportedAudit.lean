import P196.Actual196FifteenNineTwelveCZeroSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196FifteenNineTwelveCZeroSeventhHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSixthAncestorHistory t L d)
    (hZ2 : 2≤Z) (hZ7 : Z≤7)
    (hp : wordPrefix (columnSum d L) 7=[15,9,12,5,10,9,Z]) :
    CZeroSeventhAncestorHistory t L Z d := by
  exact @Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_ancestor t L Z d old hZ2 hZ7 hp

example
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSixthActualHistory t L T d) :
    CZeroSeventhActualHistory t L T d := by
  exact @Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_actual t L T d old

#check @Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_ancestor
#check @Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_actual
#print axioms Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_ancestor
#print axioms Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_actual

#check @Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_ancestor
#check @Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_actual

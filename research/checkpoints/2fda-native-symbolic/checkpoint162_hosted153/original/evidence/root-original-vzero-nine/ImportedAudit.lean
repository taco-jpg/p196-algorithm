import P196.Actual196FifteenNineTwelveCZeroVZeroNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FifteenNineTwelveCZeroSeventhHistory
open Actual196ThreeFlatVZeroSeventhHistory
open Actual196FifteenNineTwelveCZeroVZeroSeventhHistory
open Actual196ThreeFlatVZeroSeventhNineHistory
open Actual196FifteenNineTwelveCZeroVZeroNineHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroVZeroSeventhAncestorHistory t L Z d) :
    CZeroVZeroNineAncestorHistory t L Z d := by
  exact @Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_ancestor t L Z d old

#check @Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_ancestor
#print Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_ancestor
#print axioms Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_ancestor

example
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroVZeroSeventhActualHistory t L T d) :
    CZeroVZeroNineActualHistory t L T d := by
  exact @Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_actual t L T d old

#check @Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_actual
#print Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_actual
#print axioms Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_actual

#check @Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_ancestor
#check @Actual196FifteenNineTwelveCZeroVZeroNineHistory.refine_c_zero_vzero_nine_actual

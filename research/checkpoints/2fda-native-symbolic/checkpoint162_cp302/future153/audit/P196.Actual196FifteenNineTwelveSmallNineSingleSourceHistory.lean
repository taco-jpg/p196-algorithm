import P196.Actual196FifteenNineTwelveSmallNineSingleSourceHistory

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
open CapActualThreeFlatSelectedNinePredecessorHistory
open CapActualFifteenNineTwelveSelectedNinePredecessorHistory
open Actual196ThreeFlatSmallNineSingleSourceHistory
open Actual196FifteenNineTwelveSmallNineSingleSourceHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_ancestor
example
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSelectedNinePredecessorAncestorHistory t L Z d) :
    CZeroSmallNineAncestorHistory t L Z d := by
  exact @Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_ancestor t L Z d old

#print Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_ancestor
#print axioms Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_ancestor

#check @Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_actual
example
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSelectedNinePredecessorActualHistory t L T d) :
    CZeroSmallNineActualHistory t L T d := by
  exact @Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_actual t L T d old

#print Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_actual
#print axioms Actual196FifteenNineTwelveSmallNineSingleSourceHistory.refine_c_zero_small_nine_actual

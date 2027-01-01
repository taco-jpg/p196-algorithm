import P196.Actual196FifteenNineTwelveCOneLowSeventhHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FirstFamilyZeroSixthUpperHead
open Actual196ThreeFlatHighSeventhObstruction
open Actual196FifteenNineTwelveCZeroSeventhHistory

open Actual196FifteenNineTwelveCOneLowSeventhHistory
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveCOneLowSeventhHistory.actual_sixteen_sixteen_seventeen_thirteen_zero_nine_two_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[16,16,17,13,0,9,2]) : False := by
  exact @Actual196FifteenNineTwelveCOneLowSeventhHistory.actual_sixteen_sixteen_seventeen_thirteen_zero_nine_two_impossible t L d hL hd hp
#print axioms Actual196FifteenNineTwelveCOneLowSeventhHistory.actual_sixteen_sixteen_seventeen_thirteen_zero_nine_two_impossible

#check @Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_ancestor
example
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSeventhAncestorHistory t L Z d) :
    COneLowSeventhAncestorHistory t L Z d := by
  exact @Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_ancestor t L Z d old
#print axioms Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_ancestor

#check @Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_actual
example
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSeventhActualHistory t L T d) :
    COneLowSeventhActualHistory t L T d := by
  exact @Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_actual t L T d old
#print axioms Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_actual

#check @Actual196FifteenNineTwelveCOneLowSeventhHistory.actual_sixteen_sixteen_seventeen_thirteen_zero_nine_two_impossible
#check @Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_ancestor
#check @Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_actual

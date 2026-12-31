import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeEightActual
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor
open Actual196FirstGrowingFifteenEThreeEightFollowingActual
open Actual196FirstGrowingFifteenEThreeEightNineExclusionActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.refine_fifteen_e_three_twelve_five_eleventh_actual
example : ∀ (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (_history : FifteenEThreeTwelveFivePortsActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s),
    FifteenEThreeTwelveFiveEleventhActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  intro t tI L N M V K0 W0 v i h g f e a p c s history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.refine_fifteen_e_three_twelve_five_eleventh_actual
    t tI L N M V K0 W0 v i h g f e a p c s history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.refine_fifteen_e_three_twelve_five_eleventh_actual

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.fifteen_e_three_twelve_five_eleventh_actual_preserves
example : ∀ (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (_history : FifteenEThreeTwelveFiveEleventhActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s),
    FifteenEThreeTwelveFivePortsActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  intro t tI L N M V K0 W0 v i h g f e a p c s history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.fifteen_e_three_twelve_five_eleventh_actual_preserves
    t tI L N M V K0 W0 v i h g f e a p c s history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.fifteen_e_three_twelve_five_eleventh_actual_preserves

#print Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.FifteenEThreeTwelveFiveEleventhActualHistory

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.refine_fifteen_e_three_twelve_five_eleventh_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual.fifteen_e_three_twelve_five_eleventh_actual_preserves

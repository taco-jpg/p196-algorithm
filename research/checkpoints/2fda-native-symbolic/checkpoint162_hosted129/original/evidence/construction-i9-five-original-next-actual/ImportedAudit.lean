import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual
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
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.five_original_tail_actual_preserves_frame
example : ∀ (t V W : Nat)
    (c s : Nat → Nat)
    (_history : FiveOriginalTailActualFrame t V W c s),
    SameCOriginalSuccessorFrame t V W c s := by
  intro t V W c s history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.five_original_tail_actual_preserves_frame
    t V W c s history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.five_original_tail_actual_preserves_frame

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.refine_fifteen_e_three_twelve_five_original_next_actual
example : ∀ (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (_history : FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s),
    FifteenEThreeTwelveFiveOriginalNextActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  intro t tI L N M V K0 W0 v i h g f e a p c s history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.refine_fifteen_e_three_twelve_five_original_next_actual
    t tI L N M V K0 W0 v i h g f e a p c s history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.refine_fifteen_e_three_twelve_five_original_next_actual

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.fifteen_e_three_twelve_five_original_next_actual_preserves
example : ∀ (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (_history : FifteenEThreeTwelveFiveOriginalNextActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s),
    FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  intro t tI L N M V K0 W0 v i h g f e a p c s history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.fifteen_e_three_twelve_five_original_next_actual_preserves
    t tI L N M V K0 W0 v i h g f e a p c s history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.fifteen_e_three_twelve_five_original_next_actual_preserves


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.five_original_tail_actual_preserves_frame
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.refine_fifteen_e_three_twelve_five_original_next_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual.fifteen_e_three_twelve_five_original_next_actual_preserves

import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual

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
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFiveNineContinuationActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.refine_fifteen_e_three_twelve_five_nine_continuation_actual t tI L N M V K0 W0 v i h g f e a p c s history

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.refine_fifteen_e_three_twelve_five_nine_continuation_actual
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.refine_fifteen_e_three_twelve_five_nine_continuation_actual

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFiveNineContinuationActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.fifteen_e_three_twelve_five_nine_continuation_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.fifteen_e_three_twelve_five_nine_continuation_actual_preserves
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.fifteen_e_three_twelve_five_nine_continuation_actual_preserves


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.refine_fifteen_e_three_twelve_five_nine_continuation_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual.fifteen_e_three_twelve_five_nine_continuation_actual_preserves

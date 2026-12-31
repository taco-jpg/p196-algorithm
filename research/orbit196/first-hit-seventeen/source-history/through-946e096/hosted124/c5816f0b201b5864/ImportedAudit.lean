import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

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
open Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenTenthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveSevenElevenActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.refine_fifteen_e_three_twelve_seven_eleven_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveSevenTenthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.fifteen_e_three_twelve_seven_eleven_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.refine_fifteen_e_three_twelve_seven_eleven_actual
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.refine_fifteen_e_three_twelve_seven_eleven_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.fifteen_e_three_twelve_seven_eleven_actual_preserves
#print axioms Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.fifteen_e_three_twelve_seven_eleven_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.refine_fifteen_e_three_twelve_seven_eleven_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual.fifteen_e_three_twelve_seven_eleven_actual_preserves

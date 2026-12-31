import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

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
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.refine_fifteen_e_three_eight_twelve_incoming_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.fifteen_e_three_eight_twelve_incoming_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.refine_fifteen_e_three_eight_twelve_incoming_actual
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.refine_fifteen_e_three_eight_twelve_incoming_actual

#print axioms Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.fifteen_e_three_eight_twelve_incoming_actual_preserves
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.fifteen_e_three_eight_twelve_incoming_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.refine_fifteen_e_three_eight_twelve_incoming_actual
#check @Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual.fifteen_e_three_eight_twelve_incoming_actual_preserves

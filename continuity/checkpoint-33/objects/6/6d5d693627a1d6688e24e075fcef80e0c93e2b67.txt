import P196.Actual196FirstGrowingFifteenEThreeNinthActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeNinthActual.refine_fifteen_e_three_ninth_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeNinthActual.fifteen_e_three_ninth_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#print axioms Actual196FirstGrowingFifteenEThreeNinthActual.refine_fifteen_e_three_ninth_actual
#print axioms Actual196FirstGrowingFifteenEThreeNinthActual.fifteen_e_three_ninth_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeNinthActual.refine_fifteen_e_three_ninth_actual
#check @Actual196FirstGrowingFifteenEThreeNinthActual.fifteen_e_three_ninth_actual_preserves

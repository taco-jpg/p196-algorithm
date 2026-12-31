import P196.Actual196FirstGrowingFifteenEThreeEightActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightCoupling
open Actual196FirstGrowingFifteenEThreeEightSuccessor
open Actual196FirstGrowingFifteenEThreeSevenActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeEightActual

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeEightActual.refine_fifteen_e_three_eight_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeEightActual.fifteen_e_three_eight_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#print axioms Actual196FirstGrowingFifteenEThreeEightActual.refine_fifteen_e_three_eight_actual
#print axioms Actual196FirstGrowingFifteenEThreeEightActual.fifteen_e_three_eight_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeEightActual.refine_fifteen_e_three_eight_actual
#check @Actual196FirstGrowingFifteenEThreeEightActual.fifteen_e_three_eight_actual_preserves

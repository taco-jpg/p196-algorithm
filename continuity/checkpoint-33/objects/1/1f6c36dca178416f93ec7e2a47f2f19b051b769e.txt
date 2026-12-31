import P196.Actual196FirstGrowingFifteenEThreeSevenActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeSevenActual

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeSevenActual.refine_fifteen_e_three_seven_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeSevenActual.fifteen_e_three_seven_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#print axioms Actual196FirstGrowingFifteenEThreeSevenActual.refine_fifteen_e_three_seven_actual
#print axioms Actual196FirstGrowingFifteenEThreeSevenActual.fifteen_e_three_seven_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeSevenActual.refine_fifteen_e_three_seven_actual
#check @Actual196FirstGrowingFifteenEThreeSevenActual.fifteen_e_three_seven_actual_preserves

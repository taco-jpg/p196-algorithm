import P196.Actual196FirstGrowingFifteenEThreeTwelvePositiveActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual
open Actual196FirstGrowingFifteenEThreeTwelveNextPositive
open Actual196FirstGrowingFifteenEThreeTwelvePositiveActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.refine_fifteen_e_three_twelve_positive_actual t tI L N M V K0 W0 v i h g f e a p c s history

#check @Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.refine_fifteen_e_three_twelve_positive_actual
#print axioms Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.refine_fifteen_e_three_twelve_positive_actual

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.fifteen_e_three_twelve_positive_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#check @Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.fifteen_e_three_twelve_positive_actual_preserves
#print axioms Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.fifteen_e_three_twelve_positive_actual_preserves

#print Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.FifteenEThreeTwelvePositiveActualHistory

#check @Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.refine_fifteen_e_three_twelve_positive_actual
#check @Actual196FirstGrowingFifteenEThreeTwelvePositiveActual.fifteen_e_three_twelve_positive_actual_preserves

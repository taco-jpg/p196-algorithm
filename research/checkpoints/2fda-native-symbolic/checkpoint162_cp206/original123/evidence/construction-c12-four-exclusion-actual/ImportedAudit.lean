import P196.Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFourExcludedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.refine_fifteen_e_three_twelve_four_excluded_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFourExcludedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.fifteen_e_three_twelve_four_excluded_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.refine_fifteen_e_three_twelve_four_excluded_actual
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.refine_fifteen_e_three_twelve_four_excluded_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.fifteen_e_three_twelve_four_excluded_actual_preserves
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.fifteen_e_three_twelve_four_excluded_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.refine_fifteen_e_three_twelve_four_excluded_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual.fifteen_e_three_twelve_four_excluded_actual_preserves

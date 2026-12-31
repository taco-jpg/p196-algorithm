import P196.Actual196FirstGrowingFifteenEThreeEightNineExclusionActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingActual
open Actual196FirstGrowingFifteenEThreeEightNineExclusionActual

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hc8 : columnSum c V 8=9) : False := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_nine_actual_impossible t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hc8

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.refine_fifteen_e_three_eight_twelve_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_twelve_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_nine_actual_impossible
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_nine_actual_impossible

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.refine_fifteen_e_three_eight_twelve_actual
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.refine_fifteen_e_three_eight_twelve_actual

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_twelve_actual_preserves
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_twelve_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_nine_actual_impossible
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.refine_fifteen_e_three_eight_twelve_actual
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionActual.fifteen_e_three_eight_twelve_actual_preserves

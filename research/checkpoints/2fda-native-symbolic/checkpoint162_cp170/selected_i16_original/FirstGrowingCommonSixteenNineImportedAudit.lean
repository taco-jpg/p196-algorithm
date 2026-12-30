import P196.Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196C2BOneJZeroFirstGrowingNinePortHistory
open Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier
open Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingActualNinePortHistory t L N M V v e a p c),
  FirstGrowingActualCommonSixteenNineHistory t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory.refine_first_growing_actual_common_sixteen_nine_history

#check @Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory.refine_first_growing_actual_common_sixteen_nine_history
#print axioms Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory.refine_first_growing_actual_common_sixteen_nine_history

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingActualCommonSixteenNineHistory t L N M V v e a p c),
  FirstGrowingActualNinePortHistory t L N M V v e a p c :=
  Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory.first_growing_common_sixteen_nine_preserves_history

#check @Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory.first_growing_common_sixteen_nine_preserves_history
#print axioms Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory.first_growing_common_sixteen_nine_preserves_history


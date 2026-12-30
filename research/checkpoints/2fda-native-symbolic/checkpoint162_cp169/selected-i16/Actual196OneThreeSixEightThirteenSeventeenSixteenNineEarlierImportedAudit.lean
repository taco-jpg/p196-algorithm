import P196.Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196TenTwoFourCommonSixteenNineCoupling
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier

example : ∀ (t M : Nat) (i : Nat → Nat)
    (_hM : 8≤M) (_hi : Canonical (orbit 196 t) i M)
    (_hip : wordPrefix (columnSum i M) 8=[1,3,6,8,13,17,16,9]),
  SelectedCommonActualHistory t M i :=
  Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier.actual_selected_sixteen_nine_earlier_history

#check Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier.actual_selected_sixteen_nine_earlier_history
#print axioms Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier.actual_selected_sixteen_nine_earlier_history

example : ∀ (t M : Nat) (i : Nat → Nat) (_h : SelectedCommonActualHistory t M i),
  UniqueIncomingHistory t M i :=
  Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier.selected_sixteen_nine_earlier_preserves_unique_history

#check Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier.selected_sixteen_nine_earlier_preserves_unique_history
#print axioms Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier.selected_sixteen_nine_earlier_preserves_unique_history

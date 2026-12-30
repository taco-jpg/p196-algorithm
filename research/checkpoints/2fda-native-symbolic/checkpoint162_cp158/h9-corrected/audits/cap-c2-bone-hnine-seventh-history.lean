import P196.Actual196C2BOneInnerNineSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling Actual196C2BOneFixedReturnBitZero
open Actual196C2BOneHFourteenPredecessor Actual196C2BOneHFourteenHistory
open Actual196C2BOneHFourteenExcludedHistory
open Actual196C2BOneInnerNineSeventhCoupling
open Actual196C2BOneInnerNineSeventhHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_hd : Canonical (orbit 196 t) d L)
    (_old : BOneFixedReturnNineHistory t L j c n d)
    (_hSixth : BOneSixthCases j c n (columnSum d L 5)),
    BOneNineSeventhHistory t L j c n d :=
  Actual196C2BOneInnerNineSeventhHistory.refine_bone_nine_seventh_history

#check Actual196C2BOneInnerNineSeventhHistory.refine_bone_nine_seventh_history
#print axioms Actual196C2BOneInnerNineSeventhHistory.refine_bone_nine_seventh_history

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_history : BOneNineSeventhHistory t L j c n d),
    BOneFixedReturnNineHistory t L j c n d :=
  Actual196C2BOneInnerNineSeventhHistory.bone_nine_seventh_preserves_history

#check Actual196C2BOneInnerNineSeventhHistory.bone_nine_seventh_preserves_history
#print axioms Actual196C2BOneInnerNineSeventhHistory.bone_nine_seventh_preserves_history

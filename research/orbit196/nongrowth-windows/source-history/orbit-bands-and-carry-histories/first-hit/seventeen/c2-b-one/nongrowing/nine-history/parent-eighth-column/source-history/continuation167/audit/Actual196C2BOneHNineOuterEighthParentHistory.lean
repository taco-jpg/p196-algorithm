import P196.Actual196C2BOneHNineOuterEighthParentHistory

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
open Actual196C2BOneHNineOuterSeventhCoupling
open Actual196C2BOneHNineOuterSeventhHistory
open Actual196C2BOneHNineZeroReturnEighthCoupling
open Actual196C2BOneHNineOuterEighthHistory
open Actual196C2BOneHNineZeroReturnParentEight
open Actual196C2BOneHNineOuterEighthParentHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_old : BOneNineEighthHistory t L j c n d),
    BOneNineParentEighthHistory t L j c n d :=
  Actual196C2BOneHNineOuterEighthParentHistory.refine_bone_nine_parent_eighth_history

#check Actual196C2BOneHNineOuterEighthParentHistory.refine_bone_nine_parent_eighth_history
#print axioms Actual196C2BOneHNineOuterEighthParentHistory.refine_bone_nine_parent_eighth_history

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_history : BOneNineParentEighthHistory t L j c n d),
    BOneNineEighthHistory t L j c n d :=
  Actual196C2BOneHNineOuterEighthParentHistory.bone_nine_parent_eighth_preserves_history

#check Actual196C2BOneHNineOuterEighthParentHistory.bone_nine_parent_eighth_preserves_history
#print axioms Actual196C2BOneHNineOuterEighthParentHistory.bone_nine_parent_eighth_preserves_history


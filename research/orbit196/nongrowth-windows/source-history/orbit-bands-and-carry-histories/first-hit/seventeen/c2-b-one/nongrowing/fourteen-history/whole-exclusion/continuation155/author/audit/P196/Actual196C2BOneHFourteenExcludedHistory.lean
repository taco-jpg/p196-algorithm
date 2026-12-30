import P196.Actual196C2BOneHFourteenExcludedHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling Actual196C2BOneFixedReturnBitZero
open Actual196C2BOneHFourteenPredecessor
open Actual196C2BOneHFourteenHistory
open Actual196C2BOneHFourteenObstruction
open Actual196C2BOneHFourteenExcludedHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_old : BOneFixedReturnFourteenHistory t L j c n d),
  BOneFixedReturnNineHistory t L j c n d :=
  Actual196C2BOneHFourteenExcludedHistory.refine_bone_fixed_return_nine_history

#check Actual196C2BOneHFourteenExcludedHistory.refine_bone_fixed_return_nine_history
#print axioms Actual196C2BOneHFourteenExcludedHistory.refine_bone_fixed_return_nine_history

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_history : BOneFixedReturnNineHistory t L j c n d),
  BOneFixedReturnFourteenHistory t L j c n d :=
  Actual196C2BOneHFourteenExcludedHistory.bone_fixed_return_nine_preserves_history

#check Actual196C2BOneHFourteenExcludedHistory.bone_fixed_return_nine_preserves_history
#print axioms Actual196C2BOneHFourteenExcludedHistory.bone_fixed_return_nine_preserves_history


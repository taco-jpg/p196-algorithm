import P196.Actual196C2BOneHFourteenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling Actual196C2BOneFixedReturnBitZero
open Actual196C2BOneHFourteenPredecessor
open Actual196C2BOneHFourteenHistory

set_option autoImplicit false

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 5=[10,4,7,7,9])
    (_old : FixedLowerGrowingIncoming t L d),
    FixedLowerFourteenIncoming t L d :=
  Actual196C2BOneHFourteenHistory.refine_fixed_lower_fourteen_incoming

#check Actual196C2BOneHFourteenHistory.refine_fixed_lower_fourteen_incoming
#print axioms Actual196C2BOneHFourteenHistory.refine_fixed_lower_fourteen_incoming

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_history : FixedLowerFourteenIncoming t L d),
    FixedLowerGrowingIncoming t L d :=
  Actual196C2BOneHFourteenHistory.fixed_lower_fourteen_preserves_incoming

#check Actual196C2BOneHFourteenHistory.fixed_lower_fourteen_preserves_incoming
#print axioms Actual196C2BOneHFourteenHistory.fixed_lower_fourteen_preserves_incoming

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_old : BOneFixedReturnBitZeroHistory t L j c n d),
    BOneFixedReturnFourteenHistory t L j c n d :=
  Actual196C2BOneHFourteenHistory.refine_bone_fixed_return_fourteen_history

#check Actual196C2BOneHFourteenHistory.refine_bone_fixed_return_fourteen_history
#print axioms Actual196C2BOneHFourteenHistory.refine_bone_fixed_return_fourteen_history

example : ∀ (t L j c n : Nat) (d : Nat → Nat)
    (_history : BOneFixedReturnFourteenHistory t L j c n d),
    BOneFixedReturnBitZeroHistory t L j c n d :=
  Actual196C2BOneHFourteenHistory.bone_fixed_return_fourteen_preserves_history

#check Actual196C2BOneHFourteenHistory.bone_fixed_return_fourteen_preserves_history
#print axioms Actual196C2BOneHFourteenHistory.bone_fixed_return_fourteen_preserves_history

import P196.Actual196FirstGrowingFifteenRemainingOriginal

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenETwoOriginalAttachment
open Actual196FirstGrowingFifteenETwoHeadTailOriginal
open Actual196FirstGrowingFifteenETwoTenthOriginal
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingActual
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenRemainingOriginal

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c), FirstGrowingFifteenRemainingHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining

#check @Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining
#print axioms Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c), FirstGrowingFifteenRemainingHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining_from_original

#check @Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining_from_original
#print axioms Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining_from_original

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c), FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenRemainingOriginal.first_growing_fifteen_remaining_preserves

#check @Actual196FirstGrowingFifteenRemainingOriginal.first_growing_fifteen_remaining_preserves
#print axioms Actual196FirstGrowingFifteenRemainingOriginal.first_growing_fifteen_remaining_preserves


#check @Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining
#check @Actual196FirstGrowingFifteenRemainingOriginal.refine_first_growing_fifteen_remaining_from_original
#check @Actual196FirstGrowingFifteenRemainingOriginal.first_growing_fifteen_remaining_preserves

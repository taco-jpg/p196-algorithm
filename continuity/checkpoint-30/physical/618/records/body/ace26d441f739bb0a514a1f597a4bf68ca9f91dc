import P196.Actual196FirstGrowingFifteenHeadEighteenOriginal

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenHeadEighteenOriginal

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c),
  FirstGrowingFifteenHeadEighteenHistory t L N M V v e a p c :=
  Actual196FirstGrowingFifteenHeadEighteenOriginal.refine_first_growing_fifteen_head_eighteen_original

#check Actual196FirstGrowingFifteenHeadEighteenOriginal.refine_first_growing_fifteen_head_eighteen_original
#print axioms Actual196FirstGrowingFifteenHeadEighteenOriginal.refine_first_growing_fifteen_head_eighteen_original

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenHeadEighteenHistory t L N M V v e a p c),
  FirstGrowingFifteenAttachedHistory t L N M V v e a p c :=
  Actual196FirstGrowingFifteenHeadEighteenOriginal.first_growing_fifteen_head_eighteen_preserves

#check Actual196FirstGrowingFifteenHeadEighteenOriginal.first_growing_fifteen_head_eighteen_preserves
#print axioms Actual196FirstGrowingFifteenHeadEighteenOriginal.first_growing_fifteen_head_eighteen_preserves


#check @Actual196FirstGrowingFifteenHeadEighteenOriginal.refine_first_growing_fifteen_head_eighteen_original
#check @Actual196FirstGrowingFifteenHeadEighteenOriginal.first_growing_fifteen_head_eighteen_preserves

import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenETwoOriginalAttachment
open Actual196FirstGrowingFifteenETwoHeadTailOriginal
open Actual196FirstGrowingFifteenETwoTenthOriginal
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingOriginal
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreePortsOriginal
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeNinthOriginal
open Actual196FirstGrowingFifteenEThreeSevenActual
open Actual196FirstGrowingFifteenEThreeSevenOriginal
open Actual196FirstGrowingFifteenEThreeEightActual
open Actual196FirstGrowingFifteenEThreeEightOriginal
open Actual196FirstGrowingFifteenEThreeEightFollowingActual
open Actual196FirstGrowingFifteenEThreeEightFollowingOriginal
open Actual196FirstGrowingFifteenEThreeEightNineExclusionActual
open Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingOriginal
open Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
open Actual196FirstGrowingFifteenEThreeTwelvePositiveOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream
example : ∀ (t L N M V v : Nat)
    (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenEThreeTwelveFiveEleventhHistory t L N M V v
      e a p c),
    FirstGrowingFifteenEThreeTwelveFiveDownstreamHistory t L N M V v e a p c := by
  intro t L N M V v e a p c history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream
    t L N M V v e a p c history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream_from_remaining
example : ∀ (t L N M V v : Nat)
    (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c),
    FirstGrowingFifteenEThreeTwelveFiveDownstreamHistory t L N M V v e a p c := by
  intro t L N M V v e a p c history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream_from_remaining
    t L N M V v e a p c history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream_from_remaining

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.first_growing_fifteen_e_three_twelve_five_downstream_preserves
example : ∀ (t L N M V v : Nat)
    (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenEThreeTwelveFiveDownstreamHistory t L N M V v
      e a p c),
    FirstGrowingFifteenEThreeTwelveFiveEleventhHistory t L N M V v e a p c := by
  intro t L N M V v e a p c history
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.first_growing_fifteen_e_three_twelve_five_downstream_preserves
    t L N M V v e a p c history
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.first_growing_fifteen_e_three_twelve_five_downstream_preserves


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.refine_first_growing_fifteen_e_three_twelve_five_downstream_from_remaining
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal.first_growing_fifteen_e_three_twelve_five_downstream_preserves

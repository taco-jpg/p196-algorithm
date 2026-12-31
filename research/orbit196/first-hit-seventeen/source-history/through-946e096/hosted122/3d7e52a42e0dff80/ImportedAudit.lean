import P196.Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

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

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeEightFollowingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightTwelveHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightTwelveHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve_from_remaining t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeEightTwelveHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightFollowingHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.first_growing_fifteen_e_three_eight_twelve_preserves t L N M V v e a p c history

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve_from_remaining
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve_from_remaining

#print axioms Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.first_growing_fifteen_e_three_eight_twelve_preserves
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.first_growing_fifteen_e_three_eight_twelve_preserves

#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.refine_first_growing_fifteen_e_three_eight_twelve_from_remaining
#check @Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal.first_growing_fifteen_e_three_eight_twelve_preserves

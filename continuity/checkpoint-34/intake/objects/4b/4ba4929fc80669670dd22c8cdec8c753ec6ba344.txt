import P196.Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal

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
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeEightTwelveIncomingHistory
      t L N M V v e a p c) :
    FirstGrowingFifteenEThreeTwelveFourExcludedHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.refine_first_growing_fifteen_e_three_twelve_four_excluded t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeTwelveFourExcludedHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.refine_first_growing_fifteen_e_three_twelve_four_excluded_from_remaining t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeTwelveFourExcludedHistory
      t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightTwelveIncomingHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.first_growing_fifteen_e_three_twelve_four_excluded_preserves t L N M V v e a p c history

#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.refine_first_growing_fifteen_e_three_twelve_four_excluded
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.refine_first_growing_fifteen_e_three_twelve_four_excluded
#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.refine_first_growing_fifteen_e_three_twelve_four_excluded_from_remaining
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.refine_first_growing_fifteen_e_three_twelve_four_excluded_from_remaining
#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.first_growing_fifteen_e_three_twelve_four_excluded_preserves
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionOriginal.first_growing_fifteen_e_three_twelve_four_excluded_preserves

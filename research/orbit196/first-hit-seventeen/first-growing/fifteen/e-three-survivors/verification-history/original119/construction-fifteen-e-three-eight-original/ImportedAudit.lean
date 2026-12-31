import P196.Actual196FirstGrowingFifteenEThreeEightOriginal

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

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeSevenHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight_from_remaining t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeEightHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeSevenHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeEightOriginal.first_growing_fifteen_e_three_eight_preserves t L N M V v e a p c history

#print axioms Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight
#print axioms Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight_from_remaining
#print axioms Actual196FirstGrowingFifteenEThreeEightOriginal.first_growing_fifteen_e_three_eight_preserves

#check @Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight
#check @Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight_from_remaining
#check @Actual196FirstGrowingFifteenEThreeEightOriginal.first_growing_fifteen_e_three_eight_preserves

import P196.Actual196FirstGrowingFifteenEThreeNinthOriginal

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

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeNinthHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeNinthOriginal.refine_first_growing_fifteen_e_three_ninth t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeNinthHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeNinthOriginal.refine_first_growing_fifteen_e_three_ninth_from_remaining t L N M V v e a p c history

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeNinthHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c := by
  exact Actual196FirstGrowingFifteenEThreeNinthOriginal.first_growing_fifteen_e_three_ninth_preserves t L N M V v e a p c history

#print axioms Actual196FirstGrowingFifteenEThreeNinthOriginal.refine_first_growing_fifteen_e_three_ninth
#print axioms Actual196FirstGrowingFifteenEThreeNinthOriginal.refine_first_growing_fifteen_e_three_ninth_from_remaining
#print axioms Actual196FirstGrowingFifteenEThreeNinthOriginal.first_growing_fifteen_e_three_ninth_preserves

#check @Actual196FirstGrowingFifteenEThreeNinthOriginal.refine_first_growing_fifteen_e_three_ninth
#check @Actual196FirstGrowingFifteenEThreeNinthOriginal.refine_first_growing_fifteen_e_three_ninth_from_remaining
#check @Actual196FirstGrowingFifteenEThreeNinthOriginal.first_growing_fifteen_e_three_ninth_preserves

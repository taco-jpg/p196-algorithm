import P196.CapEighteenThreeSevenAncestorOriginalRestriction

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
open CapEighteenThreeSevenAncestorActualRestriction
open CapEighteenThreeSevenAncestorOriginalRestriction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeNinthHistory t L N M V v e a p c) :
    FirstGrowingFifteenNinthAncestorRestrictedHistory t L N M V v e a p c :=
  @CapEighteenThreeSevenAncestorOriginalRestriction.refine_first_growing_fifteen_ninth_ancestor_restriction t L N M V v e a p c history

#check @CapEighteenThreeSevenAncestorOriginalRestriction.refine_first_growing_fifteen_ninth_ancestor_restriction
#print axioms CapEighteenThreeSevenAncestorOriginalRestriction.refine_first_growing_fifteen_ninth_ancestor_restriction

example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenNinthAncestorRestrictedHistory t L N M V v
      e a p c) :
    FirstGrowingFifteenEThreeNinthHistory t L N M V v e a p c :=
  @CapEighteenThreeSevenAncestorOriginalRestriction.first_growing_fifteen_ninth_ancestor_restriction_preserves t L N M V v e a p c history

#check @CapEighteenThreeSevenAncestorOriginalRestriction.first_growing_fifteen_ninth_ancestor_restriction_preserves
#print axioms CapEighteenThreeSevenAncestorOriginalRestriction.first_growing_fifteen_ninth_ancestor_restriction_preserves


#check @CapEighteenThreeSevenAncestorOriginalRestriction.refine_first_growing_fifteen_ninth_ancestor_restriction
#check @CapEighteenThreeSevenAncestorOriginalRestriction.first_growing_fifteen_ninth_ancestor_restriction_preserves

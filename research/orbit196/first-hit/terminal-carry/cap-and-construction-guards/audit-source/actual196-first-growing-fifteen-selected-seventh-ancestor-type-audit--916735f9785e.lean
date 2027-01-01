import P196.Actual196FirstGrowingFifteenSelectedSeventhAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196NineOneThirteenTwelveFourSixObstruction
open Actual196SixThirteenNineSevenSelectedSeventh

open Actual196FirstGrowingFifteenSelectedSeventhAncestor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L n : Nat) (r : Nat → Nat) (hL : 7≤L) (hn : n<2)
    (hr : Canonical (orbit 196 t) r L)
    (hp : wordPrefix (columnSum r L) 7=[18,3,7,5,9,12,2+9*n]) :
    SelectedSeventhActualAncestors t L n r := by
  exact Actual196FirstGrowingFifteenSelectedSeventhAncestor.actual_selected_seventh_ancestors
    t L n r hL hn hr hp
#check @Actual196FirstGrowingFifteenSelectedSeventhAncestor.actual_selected_seventh_ancestors
#print axioms Actual196FirstGrowingFifteenSelectedSeventhAncestor.actual_selected_seventh_ancestors

#check @Actual196FirstGrowingFifteenSelectedSeventhAncestor.actual_selected_seventh_ancestors

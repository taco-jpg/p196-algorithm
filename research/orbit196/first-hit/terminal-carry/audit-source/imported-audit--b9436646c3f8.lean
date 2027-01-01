import P196.Actual196ThreeFlatSmallNineSingleSourceHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196TwoTwoOneZeroTenSixthHistory
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open CapActualOneOneZeroTenFourTenSixthHistory
open CapActualTwoTwoOneZeroTenOneOneSixthHistory
open Actual196ThreeFlatVZeroSeventhHistory
open Actual196OneOneVZeroSeventhNineHistory
open Actual196ThreeFlatVZeroSeventhNineHistory
open CapActualOneOneSelectedNinePredecessorHistory
open CapActualThreeFlatSelectedNinePredecessorHistory
open Actual196OneOneSmallNineSingleSourceHistory
open Actual196ThreeFlatSmallNineSingleSourceHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196ThreeFlatSmallNineSingleSourceHistory.refine_boundary_small_nine_history
example
    (t L S : Nat) (d : Nat → Nat)
    (old : BoundarySelectedNinePredecessorHistory t L S d) :
    BoundarySmallNineHistory t L S d := by
  exact @Actual196ThreeFlatSmallNineSingleSourceHistory.refine_boundary_small_nine_history t L S d old

#print Actual196ThreeFlatSmallNineSingleSourceHistory.refine_boundary_small_nine_history
#print axioms Actual196ThreeFlatSmallNineSingleSourceHistory.refine_boundary_small_nine_history

#check @Actual196ThreeFlatSmallNineSingleSourceHistory.refine_three_flat_small_nine_history
example
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatSelectedNinePredecessorHistory t L F d) :
    ThreeFlatSmallNineHistory t L F d := by
  exact @Actual196ThreeFlatSmallNineSingleSourceHistory.refine_three_flat_small_nine_history t L F d old

#print Actual196ThreeFlatSmallNineSingleSourceHistory.refine_three_flat_small_nine_history
#print axioms Actual196ThreeFlatSmallNineSingleSourceHistory.refine_three_flat_small_nine_history

#check @Actual196ThreeFlatSmallNineSingleSourceHistory.refine_boundary_small_nine_history
#check @Actual196ThreeFlatSmallNineSingleSourceHistory.refine_three_flat_small_nine_history

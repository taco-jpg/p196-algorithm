import P196.Actual196ThreeFlatVZeroSeventhNineHistory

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

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L S : Nat) (d : Nat → Nat)
    (old : OneOneRefinedSixthBoundaryHistory t L 0 d)
    (hS : S=12 ∨ S=13)
    (hp : wordPrefix (columnSum d L) 7=[2,2,1,0,10,0,S]) :
    BoundaryVZeroSeventhNineHistory t L S d := by
  exact @Actual196ThreeFlatVZeroSeventhNineHistory.refine_vzero_seventh_boundary_nine t L S d old hS hp

#check @Actual196ThreeFlatVZeroSeventhNineHistory.refine_vzero_seventh_boundary_nine
#print Actual196ThreeFlatVZeroSeventhNineHistory.refine_vzero_seventh_boundary_nine
#print axioms Actual196ThreeFlatVZeroSeventhNineHistory.refine_vzero_seventh_boundary_nine

example
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatVZeroSeventhHistory t L F d) :
    ThreeFlatVZeroSeventhNineHistory t L F d := by
  exact @Actual196ThreeFlatVZeroSeventhNineHistory.refine_three_flat_vzero_seventh_nine t L F d old

#check @Actual196ThreeFlatVZeroSeventhNineHistory.refine_three_flat_vzero_seventh_nine
#print Actual196ThreeFlatVZeroSeventhNineHistory.refine_three_flat_vzero_seventh_nine
#print axioms Actual196ThreeFlatVZeroSeventhNineHistory.refine_three_flat_vzero_seventh_nine

#check @Actual196ThreeFlatVZeroSeventhNineHistory.refine_vzero_seventh_boundary_nine
#check @Actual196ThreeFlatVZeroSeventhNineHistory.refine_three_flat_vzero_seventh_nine

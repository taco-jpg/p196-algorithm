import P196.Actual196ThreeFlatVZeroSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196ThreeFlatVZeroSeventhHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatSixthHistory t L 0 d)
    (hF2 : 2≤F) (hF4 : F≤4)
    (hp : wordPrefix (columnSum d L) 7=[16,16,8,4,0,9,F]) :
    ThreeFlatVZeroSeventhHistory t L F d := by
  exact @Actual196ThreeFlatVZeroSeventhHistory.refine_three_flat_vzero_seventh t L F d old hF2 hF4 hp

#check @Actual196ThreeFlatVZeroSeventhHistory.refine_three_flat_vzero_seventh
#print Actual196ThreeFlatVZeroSeventhHistory.refine_three_flat_vzero_seventh
#print axioms Actual196ThreeFlatVZeroSeventhHistory.refine_three_flat_vzero_seventh

#check @Actual196ThreeFlatVZeroSeventhHistory.refine_three_flat_vzero_seventh

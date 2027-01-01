import P196.Actual196OneOneVZeroSeventhNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TenZeroZeroNineIncomingHistory
open Actual196OneOneZeroTenFourRefinement
open CapActualOneOneZeroTenFourTenSixthHistory
open Actual196NineTenNineNineFourTenZeroObstruction
open Actual196OneOneVZeroSeventhNineHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L H : Nat) (d : Nat → Nat)
    (old : OneOneZeroTenFourTenSixthHistory t L d)
    (hH : H=5 ∨ H=6)
    (hp : wordPrefix (columnSum d L) 7=[1,1,0,10,4,10,H]) :
    OneOneVZeroSeventhNineHistory t L H d := by
  exact @Actual196OneOneVZeroSeventhNineHistory.refine_one_one_vzero_seventh_nine t L H d old hH hp

#check @Actual196OneOneVZeroSeventhNineHistory.refine_one_one_vzero_seventh_nine
#print Actual196OneOneVZeroSeventhNineHistory.refine_one_one_vzero_seventh_nine
#print axioms Actual196OneOneVZeroSeventhNineHistory.refine_one_one_vzero_seventh_nine

#check @Actual196OneOneVZeroSeventhNineHistory.refine_one_one_vzero_seventh_nine

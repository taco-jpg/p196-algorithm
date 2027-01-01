import P196.Actual196OneOneSmallNineSingleSourceHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TenZeroZeroNineIncomingHistory
open Actual196OneOneZeroTenFourRefinement
open CapActualOneOneZeroTenFourTenSixthHistory
open Actual196OneOneVZeroSeventhNineHistory
open CapActualNineTenNineNineFourNineTenPredecessorHistory
open CapActualOneOneSelectedNinePredecessorHistory
open Actual196SmallNineSingleSourceHistory
open Actual196OneOneSmallNineSingleSourceHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196OneOneSmallNineSingleSourceHistory.refine_one_one_small_nine_history
example
    (t L H : Nat) (d : Nat → Nat)
    (old : OneOneSelectedNinePredecessorHistory t L H d) :
    OneOneSmallNineHistory t L H d := by
  exact @Actual196OneOneSmallNineSingleSourceHistory.refine_one_one_small_nine_history t L H d old

#print Actual196OneOneSmallNineSingleSourceHistory.refine_one_one_small_nine_history
#print axioms Actual196OneOneSmallNineSingleSourceHistory.refine_one_one_small_nine_history

#check @Actual196OneOneSmallNineSingleSourceHistory.refine_one_one_small_nine_history

import P196.Actual196OneOneZeroTenFourRefinement

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneOneZeroTenFourRefinement
open Actual196TwoTwoOneZeroTenIncomingHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196OneOneZeroTenFourRefinement.refine_one_one_zero_ten_four_history
example
    (t L : Nat) (d : Nat → Nat)
    (old : OneOneZeroTenFourHistory t L d) :
    OneOneZeroTenFourRefinedHistory t L d := by
  exact @Actual196OneOneZeroTenFourRefinement.refine_one_one_zero_ten_four_history t L d old
#print axioms Actual196OneOneZeroTenFourRefinement.refine_one_one_zero_ten_four_history

#check @Actual196OneOneZeroTenFourRefinement.actual_one_one_zero_ten_four_refined_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,1,0,10,4]) :
    OneOneZeroTenFourRefinedHistory t L d := by
  exact @Actual196OneOneZeroTenFourRefinement.actual_one_one_zero_ten_four_refined_history t L d hL hd hp
#print axioms Actual196OneOneZeroTenFourRefinement.actual_one_one_zero_ten_four_refined_history

#check @Actual196OneOneZeroTenFourRefinement.refine_one_one_zero_ten_four_history
#check @Actual196OneOneZeroTenFourRefinement.actual_one_one_zero_ten_four_refined_history

import P196.CapActualTwoTwoOneZeroTenOneOneSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TwoTwoOneZeroTenSixthHistory
open CapActualTwoTwoOneZeroTenOneOneSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualTwoTwoOneZeroTenOneOneSixthHistory.refine_one_one_sixth_boundary
example
    (t L v : Nat) (d : Nat → Nat) (old : SixthBoundaryHistory t L v d) :
    OneOneRefinedSixthBoundaryHistory t L v d := by
  exact @CapActualTwoTwoOneZeroTenOneOneSixthHistory.refine_one_one_sixth_boundary t L v d old
#print axioms CapActualTwoTwoOneZeroTenOneOneSixthHistory.refine_one_one_sixth_boundary

#check @CapActualTwoTwoOneZeroTenOneOneSixthHistory.refine_one_one_sixth_boundary

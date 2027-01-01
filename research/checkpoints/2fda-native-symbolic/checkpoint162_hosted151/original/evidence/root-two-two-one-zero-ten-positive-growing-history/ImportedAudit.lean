import P196.Actual196TwoTwoOneZeroTenPositiveGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196TwoTwoOneZeroTenIncomingHistory Actual196TwoTwoOneZeroTenPositiveGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L : Nat) (d : Nat → Nat) (old : TwoTwoOneZeroTenHistory t L d) :
    PositiveGrowingHistory t L d :=
  refine_positive_growing_history t L d old

#print axioms Actual196TwoTwoOneZeroTenPositiveGrowingHistory.refine_positive_growing_history
#print Actual196TwoTwoOneZeroTenPositiveGrowingHistory.refine_positive_growing_history

#check @Actual196TwoTwoOneZeroTenPositiveGrowingHistory.refine_positive_growing_history

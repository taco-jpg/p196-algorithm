import P196.Actual196TwoTwoOneZeroTenSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TwoTwoOneZeroTenIncomingHistory Actual196TwoTwoOneZeroTenSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v : Nat) (d : Nat → Nat) (old : TwoTwoOneZeroTenHistory t L d)
    (hv : v<2) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[2,2,1,0,10,v]) :
    SixthBoundaryHistory t L v d :=
  refine_boundary_sixth t L v d old hv hL hp

#print axioms Actual196TwoTwoOneZeroTenSixthHistory.refine_boundary_sixth
#print Actual196TwoTwoOneZeroTenSixthHistory.refine_boundary_sixth

#check @Actual196TwoTwoOneZeroTenSixthHistory.refine_boundary_sixth

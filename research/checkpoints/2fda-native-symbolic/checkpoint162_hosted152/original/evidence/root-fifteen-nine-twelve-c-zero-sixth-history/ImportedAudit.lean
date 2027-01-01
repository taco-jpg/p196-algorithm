import P196.Actual196FifteenNineTwelveCZeroSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveCZeroBoundaryHistory Actual196FifteenNineTwelveCZeroSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v : Nat) (d : Nat → Nat) (old : ThreeFlatBoundaryHistory t L d)
    (hv : v<2) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,16,8,4,0,9+9*v]) :
    ThreeFlatSixthHistory t L v d :=
  refine_three_flat_sixth t L v d old hv hL hp

example (t L : Nat) (d : Nat → Nat) (old : CZeroBoundaryAncestorHistory t L d) :
    CZeroSixthAncestorHistory t L d :=
  refine_c_zero_sixth_ancestor t L d old

example (t L T : Nat) (d : Nat → Nat) (old : CZeroBoundaryActualHistory t L T d) :
    CZeroSixthActualHistory t L T d :=
  refine_c_zero_sixth_actual t L T d old

#print axioms Actual196FifteenNineTwelveCZeroSixthHistory.refine_three_flat_sixth
#print Actual196FifteenNineTwelveCZeroSixthHistory.refine_three_flat_sixth
#print axioms Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_ancestor
#print Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_ancestor
#print axioms Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_actual
#print Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_actual

#check @Actual196FifteenNineTwelveCZeroSixthHistory.refine_three_flat_sixth
#check @Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_ancestor
#check @Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_actual

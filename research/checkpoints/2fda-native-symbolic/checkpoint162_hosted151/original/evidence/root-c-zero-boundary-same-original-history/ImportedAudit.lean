import P196.Actual196FifteenNineTwelveCZeroBoundaryHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open Actual196FifteenNineTwelveCZeroBoundaryHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_three_flat_boundary
example
    (t L : Nat) (d : Nat → Nat) (old : SixteenSixteenEightFourZeroHistory t L d) :
    ThreeFlatBoundaryHistory t L d := by
  exact @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_three_flat_boundary t L d old
#print axioms Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_three_flat_boundary

#check @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_ancestor
example
    (t L : Nat) (d : Nat → Nat) (old : CZeroThreeFlatAncestorHistory t L d) :
    CZeroBoundaryAncestorHistory t L d := by
  exact @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_ancestor t L d old
#print axioms Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_ancestor

#check @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_actual
example
    (t L T : Nat) (d : Nat → Nat) (old : CZeroThreeFlatActualHistory t L T d) :
    CZeroBoundaryActualHistory t L T d := by
  exact @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_actual t L T d old
#print axioms Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_actual

#check @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_three_flat_boundary
#check @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_ancestor
#check @Actual196FifteenNineTwelveCZeroBoundaryHistory.refine_c_zero_boundary_actual

import P196.CapActualFifteenNineTwelveCZeroOneOneSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveCZeroSixthHistory
open CapActualFifteenNineTwelveCZeroOneOneSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_three_flat_one_one_sixth
example
    (t L v : Nat) (d : Nat → Nat) (old : ThreeFlatSixthHistory t L v d) :
    ThreeFlatOneOneSixthHistory t L v d := by
  exact @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_three_flat_one_one_sixth t L v d old
#print axioms CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_three_flat_one_one_sixth

#check @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_ancestor
example
    (t L : Nat) (d : Nat → Nat) (old : CZeroSixthAncestorHistory t L d) :
    CZeroOneOneSixthAncestorHistory t L d := by
  exact @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_ancestor t L d old
#print axioms CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_ancestor

#check @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_actual
example
    (t L T : Nat) (d : Nat → Nat) (old : CZeroSixthActualHistory t L T d) :
    CZeroOneOneSixthActualHistory t L T d := by
  exact @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_actual t L T d old
#print axioms CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_actual

#check @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_three_flat_one_one_sixth
#check @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_ancestor
#check @CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_actual

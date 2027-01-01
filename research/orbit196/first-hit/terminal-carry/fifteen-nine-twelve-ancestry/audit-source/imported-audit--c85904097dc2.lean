import P196.CapActualFifteenNineTwelveSelectedNinePredecessorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveCZeroVZeroNineHistory
open CapActualFifteenNineTwelveSelectedNinePredecessorHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_ancestor
example
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroVZeroNineAncestorHistory t L Z d) :
    CZeroSelectedNinePredecessorAncestorHistory t L Z d := by
  exact @CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_ancestor t L Z d old

#print CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_ancestor
#print axioms CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_ancestor

#check @CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_actual
example
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroVZeroNineActualHistory t L T d) :
    CZeroSelectedNinePredecessorActualHistory t L T d := by
  exact @CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_actual t L T d old

#print CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_actual
#print axioms CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_actual

#check @CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_ancestor
#check @CapActualFifteenNineTwelveSelectedNinePredecessorHistory.refine_c_zero_selected_nine_predecessor_actual

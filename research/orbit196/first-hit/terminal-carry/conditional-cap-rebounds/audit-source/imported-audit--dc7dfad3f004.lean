import P196.CapActualOneOneSelectedNinePredecessorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneOneVZeroSeventhNineHistory
open CapActualOneOneSelectedNinePredecessorHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualOneOneSelectedNinePredecessorHistory.refine_one_one_selected_nine_predecessor
example
    (t L H : Nat) (d : Nat → Nat)
    (old : OneOneVZeroSeventhNineHistory t L H d) :
    OneOneSelectedNinePredecessorHistory t L H d := by
  exact @CapActualOneOneSelectedNinePredecessorHistory.refine_one_one_selected_nine_predecessor t L H d old

#print CapActualOneOneSelectedNinePredecessorHistory.refine_one_one_selected_nine_predecessor
#print axioms CapActualOneOneSelectedNinePredecessorHistory.refine_one_one_selected_nine_predecessor

#check @CapActualOneOneSelectedNinePredecessorHistory.refine_one_one_selected_nine_predecessor

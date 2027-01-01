import P196.CapActualThreeFlatSelectedNinePredecessorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196ThreeFlatVZeroSeventhNineHistory
open CapActualThreeFlatSelectedNinePredecessorHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualThreeFlatSelectedNinePredecessorHistory.refine_boundary_selected_nine_predecessor
example
    (t L S : Nat) (d : Nat → Nat)
    (old : BoundaryVZeroSeventhNineHistory t L S d) :
    BoundarySelectedNinePredecessorHistory t L S d := by
  exact @CapActualThreeFlatSelectedNinePredecessorHistory.refine_boundary_selected_nine_predecessor t L S d old

#print CapActualThreeFlatSelectedNinePredecessorHistory.refine_boundary_selected_nine_predecessor
#print axioms CapActualThreeFlatSelectedNinePredecessorHistory.refine_boundary_selected_nine_predecessor

#check @CapActualThreeFlatSelectedNinePredecessorHistory.refine_three_flat_selected_nine_predecessor
example
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatVZeroSeventhNineHistory t L F d) :
    ThreeFlatSelectedNinePredecessorHistory t L F d := by
  exact @CapActualThreeFlatSelectedNinePredecessorHistory.refine_three_flat_selected_nine_predecessor t L F d old

#print CapActualThreeFlatSelectedNinePredecessorHistory.refine_three_flat_selected_nine_predecessor
#print axioms CapActualThreeFlatSelectedNinePredecessorHistory.refine_three_flat_selected_nine_predecessor

#check @CapActualThreeFlatSelectedNinePredecessorHistory.refine_boundary_selected_nine_predecessor
#check @CapActualThreeFlatSelectedNinePredecessorHistory.refine_three_flat_selected_nine_predecessor

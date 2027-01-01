import P196.Actual196NineFirstPredecessorFourCutsHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open CapActualNineTenNineNineFourNineTenPredecessorHistory
open Actual196NineFirstPredecessorFourCutsHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

example : ∀ (t L : Nat) (d : Nat → Nat),
    NineTenNineNineFourNineTenPredecessorHistory t L d →
    NineFirstPredecessorFourCutsHistory t L d :=
  refine_nine_first_predecessor_four_cuts

example : ∀ (t L : Nat) (d : Nat → Nat), 7≤L →
    Canonical (orbit 196 t) d L →
    wordPrefix (columnSum d L) 7=[9,10,9,9,4,9,10] →
    NineFirstPredecessorFourCutsHistory t L d :=
  actual_nine_first_predecessor_four_cuts

#print Actual196NineFirstPredecessorFourCutsHistory.refine_nine_first_predecessor_four_cuts
#print axioms Actual196NineFirstPredecessorFourCutsHistory.refine_nine_first_predecessor_four_cuts
#print Actual196NineFirstPredecessorFourCutsHistory.actual_nine_first_predecessor_four_cuts
#print axioms Actual196NineFirstPredecessorFourCutsHistory.actual_nine_first_predecessor_four_cuts

#check @Actual196NineFirstPredecessorFourCutsHistory.refine_nine_first_predecessor_four_cuts
#check @Actual196NineFirstPredecessorFourCutsHistory.actual_nine_first_predecessor_four_cuts

import P196.Actual196CommonSixteenNineHeadEighteenSecondRootHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196CommonSourceHeadEighteenSelectedPorts
open Actual196CommonSixteenNineHeadEighteenHistory
open Actual196CommonSixteenNineHeadEighteenSecondRootHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t R K c d : Nat) (r q : Nat → Nat)
    (x y z v w nr e f g o u : Nat)
    (_hr : Canonical (orbit 196 t) r R)
    (_hports : HeadEighteenSelectedEightFrame R K c d
      (columnSum r R) q x y z v w nr e f g o u)
    (_hc : c=1) (_hd : d=0) (_hf : f=1),
  y≤x :=
  Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_bit_guard

#check Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_bit_guard
#print axioms Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_bit_guard

example : ∀ (t M : Nat) (i : Nat → Nat)
    (_history : SelectedHeadEighteenActualHistory t M i),
  SelectedHeadEighteenSecondRootHistory t M i :=
  Actual196CommonSixteenNineHeadEighteenSecondRootHistory.refine_selected_head_eighteen_second_root_history

#check Actual196CommonSixteenNineHeadEighteenSecondRootHistory.refine_selected_head_eighteen_second_root_history
#print axioms Actual196CommonSixteenNineHeadEighteenSecondRootHistory.refine_selected_head_eighteen_second_root_history

example : ∀ (t M : Nat) (i : Nat → Nat)
    (_hM : 8≤M) (_hi : Canonical (orbit 196 t) i M)
    (_hip : wordPrefix (columnSum i M) 8=[1,3,6,8,13,17,16,9]),
  SelectedHeadEighteenSecondRootHistory t M i :=
  Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_root_history

#check Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_root_history
#print axioms Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_root_history

example : ∀ (t M : Nat) (i : Nat → Nat)
    (_history : SelectedHeadEighteenSecondRootHistory t M i),
  SelectedHeadEighteenActualHistory t M i :=
  Actual196CommonSixteenNineHeadEighteenSecondRootHistory.selected_second_root_preserves_head_eighteen_history

#check Actual196CommonSixteenNineHeadEighteenSecondRootHistory.selected_second_root_preserves_head_eighteen_history
#print axioms Actual196CommonSixteenNineHeadEighteenSecondRootHistory.selected_second_root_preserves_head_eighteen_history


#check @Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_bit_guard
#check @Actual196CommonSixteenNineHeadEighteenSecondRootHistory.refine_selected_head_eighteen_second_root_history
#check @Actual196CommonSixteenNineHeadEighteenSecondRootHistory.actual_selected_head_eighteen_second_root_history
#check @Actual196CommonSixteenNineHeadEighteenSecondRootHistory.selected_second_root_preserves_head_eighteen_history

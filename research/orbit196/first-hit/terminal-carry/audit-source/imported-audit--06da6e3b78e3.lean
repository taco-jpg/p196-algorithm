import P196.Actual196HeadEighteenTenTwoStepHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory
open Actual196HeadEighteenTenTwoStepHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenTwoStepHistory.refine_head_eighteen_ten_two_step
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenEarlierHistory t L r) :
    HeadEighteenTenTwoStepHistory t L r :=
  Actual196HeadEighteenTenTwoStepHistory.refine_head_eighteen_ten_two_step
    t L r old
#print axioms Actual196HeadEighteenTenTwoStepHistory.refine_head_eighteen_ten_two_step

#check @Actual196HeadEighteenTenTwoStepHistory.refine_actual_head_eighteen_zero_zero_ten_two_step
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenTwoStepHistory t R r) :=
  Actual196HeadEighteenTenTwoStepHistory.refine_actual_head_eighteen_zero_zero_ten_two_step
    t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenTwoStepHistory.refine_actual_head_eighteen_zero_zero_ten_two_step

#check @Actual196HeadEighteenTenTwoStepHistory.refine_head_eighteen_ten_two_step
#check @Actual196HeadEighteenTenTwoStepHistory.refine_actual_head_eighteen_zero_zero_ten_two_step

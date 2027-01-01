import P196.Actual196HeadEighteenTenFirstPHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory
open Actual196SixThirteenSevenFifteenTwoStep
open Actual196HeadEighteenTenTwoStepHistory
open Actual196TwelveTwelveSixSixteenFifteenOneIncoming
open Actual196HeadEighteenTenFirstPHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenFirstPHistory.refine_seven_fifteen_first_p
example
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenTwoStepActualHistory t L d) :
    SevenFifteenFirstPHistory t L d := by
  exact @Actual196HeadEighteenTenFirstPHistory.refine_seven_fifteen_first_p t L d old
#print axioms Actual196HeadEighteenTenFirstPHistory.refine_seven_fifteen_first_p

#check @Actual196HeadEighteenTenFirstPHistory.refine_head_eighteen_ten_first_p
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenTwoStepHistory t L r) :
    HeadEighteenTenFirstPHistory t L r := by
  exact @Actual196HeadEighteenTenFirstPHistory.refine_head_eighteen_ten_first_p t L r old
#print axioms Actual196HeadEighteenTenFirstPHistory.refine_head_eighteen_ten_first_p

#check @Actual196HeadEighteenTenFirstPHistory.refine_actual_head_eighteen_zero_zero_ten_first_p
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenFirstPHistory t R r) := by
  exact @Actual196HeadEighteenTenFirstPHistory.refine_actual_head_eighteen_zero_zero_ten_first_p
    t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenFirstPHistory.refine_actual_head_eighteen_zero_zero_ten_first_p

#check @Actual196HeadEighteenTenFirstPHistory.refine_seven_fifteen_first_p
#check @Actual196HeadEighteenTenFirstPHistory.refine_head_eighteen_ten_first_p
#check @Actual196HeadEighteenTenFirstPHistory.refine_actual_head_eighteen_zero_zero_ten_first_p

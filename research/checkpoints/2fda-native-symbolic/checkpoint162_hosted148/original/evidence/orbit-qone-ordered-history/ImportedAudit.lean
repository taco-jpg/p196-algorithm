import P196.Actual196HeadEighteenTenQOneOrderedHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196TwelveTwelveFifteenSevenSixIncoming
open Actual196HeadEighteenTenQOnePHistory
open Actual196HeadEighteenTenQOneOrderedHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_qone_p_ordered_incoming
example
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePIncomingHistory t L b d) :
    QOnePOrderedIncomingHistory t L b d := by
  exact @Actual196HeadEighteenTenQOneOrderedHistory.refine_qone_p_ordered_incoming t L b d old
#print axioms Actual196HeadEighteenTenQOneOrderedHistory.refine_qone_p_ordered_incoming

#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_seven_fifteen_qone_ordered
example
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOnePHistory t L d) :
    SevenFifteenQOneOrderedHistory t L d := by
  exact @Actual196HeadEighteenTenQOneOrderedHistory.refine_seven_fifteen_qone_ordered t L d old
#print axioms Actual196HeadEighteenTenQOneOrderedHistory.refine_seven_fifteen_qone_ordered

#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_head_eighteen_ten_qone_ordered
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOnePHistory t L r) :
    HeadEighteenTenQOneOrderedHistory t L r := by
  exact @Actual196HeadEighteenTenQOneOrderedHistory.refine_head_eighteen_ten_qone_ordered t L r old
#print axioms Actual196HeadEighteenTenQOneOrderedHistory.refine_head_eighteen_ten_qone_ordered

#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_actual_head_eighteen_zero_zero_ten_qone_ordered
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneOrderedHistory t R r) := by
  exact @Actual196HeadEighteenTenQOneOrderedHistory.refine_actual_head_eighteen_zero_zero_ten_qone_ordered t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenQOneOrderedHistory.refine_actual_head_eighteen_zero_zero_ten_qone_ordered

#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_qone_p_ordered_incoming
#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_seven_fifteen_qone_ordered
#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_head_eighteen_ten_qone_ordered
#check @Actual196HeadEighteenTenQOneOrderedHistory.refine_actual_head_eighteen_zero_zero_ten_qone_ordered

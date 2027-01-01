import P196.Actual196HeadEighteenTenQOneMixedSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196HeadEighteenTenQOneMixedSixthHistory
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenTenQOneMiddleBitsHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_qone_p_mixed_sixth_incoming
example
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePMiddleBitsIncomingHistory t L b d) :
    QOnePMixedSixthIncomingHistory t L b d := by
  exact @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_qone_p_mixed_sixth_incoming t L b d old
#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_qone_p_mixed_sixth_incoming

#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_seven_fifteen_qone_mixed_sixth
example
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOneMiddleBitsHistory t L d) :
    SevenFifteenQOneMixedSixthHistory t L d := by
  exact @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_seven_fifteen_qone_mixed_sixth t L d old
#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_seven_fifteen_qone_mixed_sixth

#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_head_eighteen_ten_qone_mixed_sixth
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOneMiddleBitsHistory t L r) :
    HeadEighteenTenQOneMixedSixthHistory t L r := by
  exact @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_head_eighteen_ten_qone_mixed_sixth t L r old
#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_head_eighteen_ten_qone_mixed_sixth

#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_mixed_sixth
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneMixedSixthHistory t R r) := by
  exact @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_mixed_sixth t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_mixed_sixth

#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_qone_p_mixed_sixth_incoming
#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_seven_fifteen_qone_mixed_sixth
#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_head_eighteen_ten_qone_mixed_sixth
#check @Actual196HeadEighteenTenQOneMixedSixthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_mixed_sixth

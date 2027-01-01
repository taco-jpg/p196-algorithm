import P196.Actual196HeadEighteenTenQOneSixFifteenAncestorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196HeadEighteenTenQOneSixFifteenAncestorHistory
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenTenQOneMixedSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_qone_p_six_fifteen_ancestor
example
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePMixedSixthIncomingHistory t L b d) :
    QOnePSixFifteenAncestorHistory t L b d := by
  exact @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_qone_p_six_fifteen_ancestor t L b d old
#print axioms Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_qone_p_six_fifteen_ancestor

#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_seven_fifteen_qone_six_fifteen_ancestor
example
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOneMixedSixthHistory t L d) :
    SevenFifteenQOneSixFifteenAncestorHistory t L d := by
  exact @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_seven_fifteen_qone_six_fifteen_ancestor t L d old
#print axioms Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_seven_fifteen_qone_six_fifteen_ancestor

#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_head_eighteen_ten_qone_six_fifteen_ancestor
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOneMixedSixthHistory t L r) :
    HeadEighteenTenQOneSixFifteenAncestorHistory t L r := by
  exact @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_head_eighteen_ten_qone_six_fifteen_ancestor t L r old
#print axioms Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_head_eighteen_ten_qone_six_fifteen_ancestor

#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_fifteen_ancestor
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneSixFifteenAncestorHistory t R r) := by
  exact @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_fifteen_ancestor t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_fifteen_ancestor

#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_qone_p_six_fifteen_ancestor
#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_seven_fifteen_qone_six_fifteen_ancestor
#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_head_eighteen_ten_qone_six_fifteen_ancestor
#check @Actual196HeadEighteenTenQOneSixFifteenAncestorHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_fifteen_ancestor

import P196.Actual196HeadEighteenTenQOneZeroThirdHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196HeadEighteenTenQOneZeroThirdHistory
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenTenQOneOrderedHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_qone_p_zero_third_incoming
example
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePOrderedIncomingHistory t L b d) :
    QOnePZeroThirdIncomingHistory t L b d := by
  exact @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_qone_p_zero_third_incoming t L b d old
#print axioms Actual196HeadEighteenTenQOneZeroThirdHistory.refine_qone_p_zero_third_incoming

#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_seven_fifteen_qone_zero_third
example
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOneOrderedHistory t L d) :
    SevenFifteenQOneZeroThirdHistory t L d := by
  exact @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_seven_fifteen_qone_zero_third t L d old
#print axioms Actual196HeadEighteenTenQOneZeroThirdHistory.refine_seven_fifteen_qone_zero_third

#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_head_eighteen_ten_qone_zero_third
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOneOrderedHistory t L r) :
    HeadEighteenTenQOneZeroThirdHistory t L r := by
  exact @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_head_eighteen_ten_qone_zero_third t L r old
#print axioms Actual196HeadEighteenTenQOneZeroThirdHistory.refine_head_eighteen_ten_qone_zero_third

#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_actual_head_eighteen_zero_zero_ten_qone_zero_third
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneZeroThirdHistory t R r) := by
  exact @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_actual_head_eighteen_zero_zero_ten_qone_zero_third t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenQOneZeroThirdHistory.refine_actual_head_eighteen_zero_zero_ten_qone_zero_third

#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_qone_p_zero_third_incoming
#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_seven_fifteen_qone_zero_third
#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_head_eighteen_ten_qone_zero_third
#check @Actual196HeadEighteenTenQOneZeroThirdHistory.refine_actual_head_eighteen_zero_zero_ten_qone_zero_third

import P196.Actual196HeadEighteenTenQOneMiddleBitsHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196HeadEighteenTenQOneMiddleBitsHistory
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenTenQOneZeroThirdHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_qone_p_middle_bits_incoming
example
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePZeroThirdIncomingHistory t L b d) :
    QOnePMiddleBitsIncomingHistory t L b d := by
  exact @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_qone_p_middle_bits_incoming t L b d old
#print axioms Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_qone_p_middle_bits_incoming

#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_seven_fifteen_qone_middle_bits
example
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOneZeroThirdHistory t L d) :
    SevenFifteenQOneMiddleBitsHistory t L d := by
  exact @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_seven_fifteen_qone_middle_bits t L d old
#print axioms Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_seven_fifteen_qone_middle_bits

#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_head_eighteen_ten_qone_middle_bits
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOneZeroThirdHistory t L r) :
    HeadEighteenTenQOneMiddleBitsHistory t L r := by
  exact @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_head_eighteen_ten_qone_middle_bits t L r old
#print axioms Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_head_eighteen_ten_qone_middle_bits

#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_actual_head_eighteen_zero_zero_ten_qone_middle_bits
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneMiddleBitsHistory t R r) := by
  exact @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_actual_head_eighteen_zero_zero_ten_qone_middle_bits t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_actual_head_eighteen_zero_zero_ten_qone_middle_bits

#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_qone_p_middle_bits_incoming
#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_seven_fifteen_qone_middle_bits
#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_head_eighteen_ten_qone_middle_bits
#check @Actual196HeadEighteenTenQOneMiddleBitsHistory.refine_actual_head_eighteen_zero_zero_ten_qone_middle_bits

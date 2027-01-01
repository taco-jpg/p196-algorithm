import P196.Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn (OverflowTail NoOverflow)
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory
open Actual196SixThirteenSevenFifteenTwoStep
open Actual196HeadEighteenTenTwoStepHistory
open Actual196TwelveTwelveSixSixteenFifteenOneIncoming
open Actual196HeadEighteenTenFirstPHistory
open Actual196TwelveTwelveFifteenSevenSixIncoming
open Actual196HeadEighteenTenQOnePHistory
open Actual196HeadEighteenTenQOneOrderedHistory
open Actual196HeadEighteenTenQOneZeroThirdHistory
open Actual196HeadEighteenTenQOneMiddleBitsHistory
open Actual196FifteenZeroSevenMixedSixthBounds
open Actual196HeadEighteenTenQOneMixedSixthHistory
open Actual196FifteenZeroSevenSixFifteenAncestorHistory
open Actual196HeadEighteenTenQOneSixFifteenAncestorHistory
open Actual196FifteenZeroSevenSixSixAncestorHistory

open Actual196HeadEighteenTenQOneSixSixAncestorHistory
open Actual196SixteenTwelveZeroTwelveZeroObstruction

open Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_mixed_six_six_positive_fifth
example
    (t L B : Nat) (d : Nat → Nat)
    (old : MixedSixSixActualHistory t L B d) :
    MixedSixSixPositiveFifthHistory t L B d := by
  exact @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_mixed_six_six_positive_fifth t L B d old
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_mixed_six_six_positive_fifth

#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_qone_p_six_six_positive_fifth
example
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePSixSixAncestorHistory t L b d) :
    QOnePSixSixPositiveFifthHistory t L b d := by
  exact @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_qone_p_six_six_positive_fifth t L b d old
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_qone_p_six_six_positive_fifth

#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_seven_fifteen_qone_six_six_positive_fifth
example
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOneSixSixAncestorHistory t L d) :
    SevenFifteenQOneSixSixPositiveFifthHistory t L d := by
  exact @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_seven_fifteen_qone_six_six_positive_fifth t L d old
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_seven_fifteen_qone_six_six_positive_fifth

#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_head_eighteen_ten_qone_six_six_positive_fifth
example
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOneSixSixAncestorHistory t L r) :
    HeadEighteenTenQOneSixSixPositiveFifthHistory t L r := by
  exact @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_head_eighteen_ten_qone_six_six_positive_fifth t L r old
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_head_eighteen_ten_qone_six_six_positive_fifth

#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_six_positive_fifth
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneSixSixPositiveFifthHistory t R r) := by
  exact @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_six_positive_fifth t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_six_positive_fifth


#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_mixed_six_six_positive_fifth
#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_qone_p_six_six_positive_fifth
#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_seven_fifteen_qone_six_six_positive_fifth
#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_head_eighteen_ten_qone_six_six_positive_fifth
#check @Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_six_positive_fifth

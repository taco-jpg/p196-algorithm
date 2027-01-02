import P196.Actual196GrowingTailFlanks
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
set_option autoImplicit false
example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 22<L)
    (hg : carry q L=1) (h18 : q 18=17) (h19 : q 19=17)
    (h20 : q 20=12) (hw17 : 1≤digitWeight (q 17) ∧ digitWeight (q 17)≤3)
    (hlow : GrowingLow (nextColumns q L) (nextWidth q L)) :
    (digitWeight (q 17)=1 → q 16≠9 → 8≤digitWeight (q 16)) ∧
    (digitWeight (q 17)=3 → q 16≠9 → digitWeight (q 16)≠5) ∧
    digitWeight (q 21)≠5 ∧
    (digitWeight (q 21)=6 → q 22≠9 → 3≤digitWeight (q 22)) ∧
    nextColumns (nextColumns q L) (nextWidth q L) 20=9 := by
  exact Actual196GrowingTailFlanks.growing_tail_flank_constraints q L ha hL hg h18 h19 h20 hw17 hlow
#print axioms Actual196GrowingTailFlanks.growing_tail_flank_constraints

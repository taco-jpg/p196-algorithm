import P196.Actual196GrowingTailPredecessor
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
set_option autoImplicit false
example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 20<L)
    (hg : carry q L=1) (h18 : 17≤q 18 ∧ q 18≤18)
    (h19 : q 19=17) (h20 : q 20=12)
    (hlow : GrowingLow (nextColumns q L) (nextWidth q L)) :
    q 18=17 ∧
      (q 17=1 ∨ q 17=2 ∨ q 17=3 ∨ q 17=10 ∨ q 17=11 ∨ q 17=12) := by
  exact Actual196GrowingTailPredecessor.growing_tail_predecessor q L ha hL hg h18 h19 h20 hlow
#print axioms Actual196GrowingTailPredecessor.growing_tail_predecessor

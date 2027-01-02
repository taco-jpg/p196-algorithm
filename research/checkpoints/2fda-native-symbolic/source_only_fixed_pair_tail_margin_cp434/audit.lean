import P196.Actual196NongrowingFixedPairTailMargin
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
set_option autoImplicit false
example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 20<L)
    (hmode : carry q L=0) (h18 : 17≤q 18 ∧ q 18≤18)
    (h19 : q 19=17) (h20 : q 20=12) :
    (nextWidth q L=L) ∧
      (15≤nextColumns q L 18 ∧ nextColumns q L 18≤18) ∧
      nextColumns q L 19=16 ∧
      nextColumns q L 18≠9 ∧ nextColumns q L 19≠9 ∧
      13≤digitWeight (nextColumns q L 18)+digitWeight (nextColumns q L 19) := by
  exact Actual196NongrowingFixedPairTailMargin.nongrowing_fixed_pair q L ha hL hmode h18 h19 h20
#print axioms Actual196NongrowingFixedPairTailMargin.nongrowing_fixed_pair

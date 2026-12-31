import P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (t W r : Nat) (d : Nat → Nat) (room : 6≤W) (hr : r<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,17,0,6+9*r]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion.actual_ten_four_six_seventeen_zero_tail_impossible t W r d room hr can word

#print axioms P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion.actual_ten_four_six_seventeen_zero_tail_impossible

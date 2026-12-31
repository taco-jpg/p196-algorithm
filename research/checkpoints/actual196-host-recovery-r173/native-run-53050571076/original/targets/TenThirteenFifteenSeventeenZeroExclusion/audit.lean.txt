import P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (head : wordPrefix (columnSum d W) 5=[10,13,15,17,0]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion.actual_ten_thirteen_fifteen_seventeen_zero_impossible t W d can head

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion.actual_ten_thirteen_fifteen_seventeen_zero_impossible

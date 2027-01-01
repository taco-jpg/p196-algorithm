import P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (t W v w : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,6,14,9,v,w]) :
    w≤v+10 := by
  exact P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion.actual_one_six_fourteen_nine_sixth_bound t W v w d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion.actual_one_six_fourteen_nine_sixth_bound

example
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,13,15,17,9,15]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion.actual_ten_thirteen_fifteen_seventeen_nine_fifteen_impossible t W d can word

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion.actual_ten_thirteen_fifteen_seventeen_nine_fifteen_impossible

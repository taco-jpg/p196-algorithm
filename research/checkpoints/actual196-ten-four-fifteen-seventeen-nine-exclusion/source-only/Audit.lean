import P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,5,11,14]) :
    6≤columnSum d W 4 := by
  exact P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion.actual_one_five_eleven_fourteen_fifth_lower t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion.actual_one_five_eleven_fourteen_fifth_lower

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,15,17,9]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion.actual_ten_four_fifteen_seventeen_nine_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion.actual_ten_four_fifteen_seventeen_nine_impossible

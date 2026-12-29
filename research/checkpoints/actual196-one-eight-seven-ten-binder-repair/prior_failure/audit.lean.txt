import P196.Actual196NongrowthAdjacency.OneEightSevenTenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,8,7,10]) : False := by
  exact P196.Actual196NongrowthAdjacency.OneEightSevenTenExclusion.actual196_one_eight_seven_ten_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.OneEightSevenTenExclusion.actual196_one_eight_seven_ten_impossible

import P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion
set_option autoImplicit false
example
    (t W C : Nat) (d : Nat → Nat)
    (room : 5≤W) (small : C≤8)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[7,6,C]) : False := by
  exact actual_seven_six_small_third_impossible t W C d room small can word
#print axioms P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion.actual_seven_six_small_third_impossible

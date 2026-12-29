import P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[7,8,11]) : False := by
  exact P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion.actual196_seven_eight_eleven_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion.actual196_seven_eight_eleven_impossible

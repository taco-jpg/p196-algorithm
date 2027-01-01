import P196.Actual196NongrowthAdjacency.ElevenEightSixteenEighteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t W : Nat) (d : Nat → Nat) (room : 4≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[11,8,16,18]) : False := by
  exact P196.Actual196NongrowthAdjacency.ElevenEightSixteenEighteenExclusion.actual_eleven_eight_sixteen_eighteen_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.ElevenEightSixteenEighteenExclusion.actual_eleven_eight_sixteen_eighteen_impossible

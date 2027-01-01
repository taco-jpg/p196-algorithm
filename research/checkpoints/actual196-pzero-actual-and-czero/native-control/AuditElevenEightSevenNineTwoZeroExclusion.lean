import P196.Actual196NongrowthAdjacency.ElevenEightSevenNineTwoZeroExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[11,8,7,9,2,0]) : False := by
  exact P196.Actual196NongrowthAdjacency.ElevenEightSevenNineTwoZeroExclusion.actual_eleven_eight_seven_nine_two_zero_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.ElevenEightSevenNineTwoZeroExclusion.actual_eleven_eight_seven_nine_two_zero_impossible

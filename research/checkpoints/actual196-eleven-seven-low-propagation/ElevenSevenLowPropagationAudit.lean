import P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation

namespace P196.Root95Recovery134AuditElevenSevenLowPropagation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,13,12]) : False := by
  exact P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation.actual196_five_thirteen_twelve_impossible k W d hW hcanon hprefix

example
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W) (hvlo : 4≤v) (hvhi : v≤6)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[11,7,v]) : False := by
  exact P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation.actual196_eleven_seven_four_through_six_impossible k W v d hW hvlo hvhi hcanon hprefix

end P196.Root95Recovery134AuditElevenSevenLowPropagation

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation.actual196_five_thirteen_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation.actual196_eleven_seven_four_through_six_impossible

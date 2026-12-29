import P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion

namespace P196.Root95EighteenSeventeenBZeroAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


example
    (k W c : Nat) (d : Nat → Nat) (hW : 4≤W) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[9,8,11,11+4*c]) : False := by
  exact P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion.actual_nine_eight_eleven_small_impossible k W c d hW hc hcanon hprefix

example
    (k W c : Nat) (d : Nat → Nat) (hW : 5≤W) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[18,17,3,3+9*c]) : False := by
  exact P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion.actual_eighteen_seventeen_three_impossible k W c d hW hc hcanon hprefix

end P196.Root95EighteenSeventeenBZeroAudit

#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion.actual_nine_eight_eleven_small_impossible
#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion.actual_eighteen_seventeen_three_impossible

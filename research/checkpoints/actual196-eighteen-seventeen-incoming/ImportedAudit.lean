import P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming

namespace P196.Root95EighteenSeventeenAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


example
    (b c : Nat) (hb : b<2) (hc : c<2) :
    noOverflowPred [18,17,3+9*b,3+9*c] 0 0 =
      [[9,8,11+5*b,11-10*b+4*c]] := by
  exact P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming.eighteen_seventeen_nongrowing_inverse b c hb hc

example
    (k W b c : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hb : b<2) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[18,17,3+9*b,3+9*c]) :
    ∃ e K, SameNongrowingFourStep k W d e K
      [18,17,3+9*b,3+9*c] [9,8,11+5*b,11-10*b+4*c] ∧
      6≤W ∧ W≠7 ∧ (W=6 → b=0 ∧ c=0) := by
  exact P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming.actual_eighteen_seventeen_incoming k W b c d hW hb hc hcanon hprefix

end P196.Root95EighteenSeventeenAudit

#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming.eighteen_seventeen_nongrowing_inverse
#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming.actual_eighteen_seventeen_incoming
#print Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep

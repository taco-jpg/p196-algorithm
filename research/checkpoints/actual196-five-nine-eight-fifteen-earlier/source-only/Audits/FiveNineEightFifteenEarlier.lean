import P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier
set_option autoImplicit false
set_option Elab.async false

example
    (w : Nat) (s : List Nat) (history : OverflowTail [9,8,w] s 14 1 1) :
    w≤14 := by
  exact P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.growing_fourth_bound w s history

example
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (hK : 4≤K)
    (word : wordPrefix (nextColumns q K) 4=[5,9,8,15]) :
    DecimalDigits.carry q K=0 := by
  exact P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.forward_mode_zero q K ad hK word

example
    (s : List Nat) (history : NoOverflow [5,9,8,15] s 0 0) :
    s=[2,9,14,7] ∨ s=[2,14,13,17] := by
  exact P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.nongrowing_sources s history

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[5,9,8,15]) :
    EarlierHistory t L d := by
  exact P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.actual_five_nine_eight_fifteen_earlier_history t L d hL can word

#print axioms P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.growing_fourth_bound
#print axioms P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.forward_mode_zero
#print axioms P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.nongrowing_sources
#print axioms P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier.actual_five_nine_eight_fifteen_earlier_history

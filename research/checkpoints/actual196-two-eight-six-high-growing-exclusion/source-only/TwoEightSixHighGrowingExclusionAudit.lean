import P196.Actual196NongrowthAdjacency.TwoEightSixHighGrowingExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open P196.Actual196NongrowthAdjacency.TwoEightSixHighGrowingExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (y : Nat) (high : 11≤y) (s : List Nat)
    (history : OverflowTail [8,6,y] s 11 1 1) : False :=
  two_eight_six_high_growing_tail_impossible y high s history

example
    (y : Nat) (high : 11≤y) (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 4≤K)
    (image : wordPrefix (nextColumns q K) 4=[2,8,6,y]) :
    DecimalDigits.carry q K=0 :=
  two_eight_six_high_forward_nongrowing y high q K ad room image

#print axioms P196.Actual196NongrowthAdjacency.TwoEightSixHighGrowingExclusion.two_eight_six_high_growing_tail_impossible
#print axioms P196.Actual196NongrowthAdjacency.TwoEightSixHighGrowingExclusion.two_eight_six_high_forward_nongrowing

import P196.Actual196NongrowthAdjacency.FourteenThirteenZeroZeroExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.FourteenThirteenZeroZeroExclusion
set_option autoImplicit false

example
    (s : List Nat) (h : NoOverflow [14,13,0,0] s 0 0) : False :=
  nongrowing_fourteen_thirteen_zero_zero_impossible s h

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[14,13,0,0]) : False :=
  actual_fourteen_thirteen_zero_zero_impossible t L d hL can word

#print axioms nongrowing_fourteen_thirteen_zero_zero_impossible
#print axioms actual_fourteen_thirteen_zero_zero_impossible

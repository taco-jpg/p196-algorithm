import P196.Actual196FourteenThirteenNineGrowingEarlier
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenThirteenNineGrowingEarlier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,13,9,1+4*b]) :
    FourteenThirteenNineGrowingEarlierHistory t L b d :=
  @Actual196FourteenThirteenNineGrowingEarlier.actual_fourteen_thirteen_nine_growing_earlier t L b d hL hb hd hp

#print axioms Actual196FourteenThirteenNineGrowingEarlier.actual_fourteen_thirteen_nine_growing_earlier

#check @Actual196FourteenThirteenNineGrowingEarlier.actual_fourteen_thirteen_nine_growing_earlier

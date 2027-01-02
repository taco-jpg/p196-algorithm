import P196.Actual196SixteenNineNineSmallFourthRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SixteenNineNineSmallFourthRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,9,9,2*b]) :
    ∃ e K, SameNongrowingFourStep t L d e K
      [16,9,9,2*b] [8,4,9,10+b] :=
  @Actual196SixteenNineNineSmallFourthRestriction.actual_sixteen_nine_nine_small_fourth_predecessor t L b d hL hb hd hp

#print axioms Actual196SixteenNineNineSmallFourthRestriction.actual_sixteen_nine_nine_small_fourth_predecessor

#check @Actual196SixteenNineNineSmallFourthRestriction.actual_sixteen_nine_nine_small_fourth_predecessor

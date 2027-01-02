import P196.Actual196EightFourNineTenBitHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196EightFourNineTenBitHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,9,1,11]) :
    TenNineOneElevenGrowingHistory t L d :=
  @Actual196EightFourNineTenBitHistory.actual_ten_nine_one_eleven_growing_history t L d hL hd hp

example
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,4,9,10+b]) :
    EightFourNineTenBitHistory t L b d :=
  @Actual196EightFourNineTenBitHistory.actual_eight_four_nine_ten_bit_history t L b d hL hb hd hp

#print axioms Actual196EightFourNineTenBitHistory.actual_ten_nine_one_eleven_growing_history
#print axioms Actual196EightFourNineTenBitHistory.actual_eight_four_nine_ten_bit_history

#check @Actual196EightFourNineTenBitHistory.actual_ten_nine_one_eleven_growing_history
#check @Actual196EightFourNineTenBitHistory.actual_eight_four_nine_ten_bit_history

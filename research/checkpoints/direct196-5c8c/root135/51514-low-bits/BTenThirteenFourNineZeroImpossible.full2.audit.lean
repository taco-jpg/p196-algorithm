import P196.Direct196Overflow.BTenThirteenFourNineZeroImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
set_option autoImplicit false

#check (_root_.Direct196Overflow.BTenThirteenFourNineZeroImpossible.actual_five_six_twelve_four_zero_impossible :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 5=[5,6,12,4,0] → False)

#check (_root_.Direct196Overflow.BTenThirteenFourNineZeroImpossible.actual_ten_thirteen_four_nine_zero_impossible :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 5=[10,13,4,9,0] → False)

#print axioms Direct196Overflow.BTenThirteenFourNineZeroImpossible.actual_five_six_twelve_four_zero_impossible
#print axioms Direct196Overflow.BTenThirteenFourNineZeroImpossible.actual_ten_thirteen_four_nine_zero_impossible

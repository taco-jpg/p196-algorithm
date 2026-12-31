import P196.Direct196Overflow.BTenThirteenThirteenEighteenImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
set_option autoImplicit false

#check (_root_.Direct196Overflow.BTenThirteenThirteenEighteenImpossible.actual_five_six_sixteen_eighteen_impossible :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[5,6,16,18] → False)

#check (_root_.Direct196Overflow.BTenThirteenThirteenEighteenImpossible.actual_ten_thirteen_thirteen_eighteen_impossible :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[10,13,13,18] → False)

#print axioms Direct196Overflow.BTenThirteenThirteenEighteenImpossible.actual_five_six_sixteen_eighteen_impossible
#print axioms Direct196Overflow.BTenThirteenThirteenEighteenImpossible.actual_ten_thirteen_thirteen_eighteen_impossible

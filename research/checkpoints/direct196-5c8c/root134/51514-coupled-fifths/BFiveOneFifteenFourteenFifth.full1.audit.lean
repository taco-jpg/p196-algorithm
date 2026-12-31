import P196.Direct196Overflow.BFiveOneFifteenFourteenFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
set_option autoImplicit false

#check (_root_.Direct196Overflow.BFiveOneFifteenFourteenFifth.previous_five_one_fifteen_fourteen_fifth :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[5,1,15,14] →
    (_root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt t n d ∧
      (columnSum d n 4=9 ∨ (14≤columnSum d n 4 ∧ columnSum d n 4≤17))))

#print axioms Direct196Overflow.BFiveOneFifteenFourteenFifth.previous_five_one_fifteen_fourteen_fifth

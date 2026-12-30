import P196.Direct196Overflow.BSevenElevenTightening
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
set_option autoImplicit false

#check (_root_.Direct196Overflow.BSevenElevenTightening.actual_sixteen_thirteen_eighteen_impossible :
  (t n : Nat) → (d : Nat → Nat) → 4 ≤ n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3 = [16,13,18] → False)

#check (_root_.Direct196Overflow.BSevenElevenTightening.actual_seven_eleven_third_le_twelve :
  (t n : Nat) → (d : Nat → Nat) → 5 ≤ n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 2 = [7,11] → columnSum d n 2 ≤ 12)

#check (_root_.Direct196Overflow.BSevenElevenTightening.actual_fifteen_three_third_le_six :
  (t n : Nat) → (d : Nat → Nat) → 4 ≤ n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 2 = [15,3] → columnSum d n 2 ≤ 6)

#print axioms Direct196Overflow.BSevenElevenTightening.actual_sixteen_thirteen_eighteen_impossible
#print axioms Direct196Overflow.BSevenElevenTightening.actual_seven_eleven_third_le_twelve
#print axioms Direct196Overflow.BSevenElevenTightening.actual_fifteen_three_third_le_six

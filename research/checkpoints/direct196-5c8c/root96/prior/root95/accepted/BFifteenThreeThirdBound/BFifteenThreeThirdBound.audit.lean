import P196.Direct196Overflow.BFifteenThreeThirdBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
set_option autoImplicit false

#check (_root_.Direct196Overflow.BFifteenThreeThirdBound.actual_fifteen_three_third_le_eight :
  (t n : Nat) → (d : Nat → Nat) → 4 ≤ n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 2 = [15,3] → columnSum d n 2 ≤ 8)

#print axioms Direct196Overflow.BFifteenThreeThirdBound.actual_fifteen_three_third_le_eight

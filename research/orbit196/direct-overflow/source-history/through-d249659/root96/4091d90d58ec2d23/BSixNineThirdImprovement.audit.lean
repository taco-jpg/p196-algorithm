import P196.Direct196Overflow.BSixNineThirdImprovement
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
set_option autoImplicit false

#check (_root_.Direct196Overflow.BSixNineThirdImprovement.actual_seven_eleven_third_le_thirteen :
  (t n : Nat) → (d : Nat → Nat) → 5 ≤ n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 2=[7,11] → columnSum d n 2≤13)
#check (_root_.Direct196Overflow.BSixNineThirdImprovement.actual_fifteen_three_nine_impossible :
  (t n : Nat) → (d : Nat → Nat) → 4 ≤ n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[15,3,9] → False)
#check (_root_.Direct196Overflow.BSixNineThirdImprovement.actual_six_nine_third_le_twelve :
  (t n : Nat) → (d : Nat → Nat) → 5 ≤ n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 2=[6,9] → columnSum d n 2≤12)

#print axioms Direct196Overflow.BSixNineThirdImprovement.actual_seven_eleven_third_le_thirteen
#print axioms Direct196Overflow.BSixNineThirdImprovement.actual_fifteen_three_nine_impossible
#print axioms Direct196Overflow.BSixNineThirdImprovement.actual_six_nine_third_le_twelve

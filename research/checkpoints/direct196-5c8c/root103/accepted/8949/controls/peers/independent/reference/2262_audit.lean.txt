import P196.Direct196Overflow.BTwoTwoSixTwoObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false

#check (_root_.Direct196Overflow.BTwoTwoSixTwoObstruction.actual_two_two_six_two_impossible :
  (t L : Nat) → (d : Nat → Nat) → 5≤L →
  Canonical (orbit 196 t) d L →
  wordPrefix (columnSum d L) 4=[2,2,6,2] → False)

#check (_root_.Direct196Overflow.BTwoTwoSixTwoObstruction.actual_four_four_twelve_four_impossible :
  (t L : Nat) → (d : Nat → Nat) → 5≤L →
  Canonical (orbit 196 t) d L →
  wordPrefix (columnSum d L) 4=[4,4,12,4] → False)

#print axioms Direct196Overflow.BTwoTwoSixTwoObstruction.actual_two_two_six_two_impossible
#print axioms Direct196Overflow.BTwoTwoSixTwoObstruction.actual_four_four_twelve_four_impossible

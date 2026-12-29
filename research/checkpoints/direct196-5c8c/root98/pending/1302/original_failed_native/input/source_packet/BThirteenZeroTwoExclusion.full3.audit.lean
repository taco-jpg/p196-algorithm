import P196.Direct196Overflow.BThirteenZeroTwoExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false

#check (_root_.Direct196Overflow.BThirteenZeroTwoExclusion.actual_three_five_zero_impossible :
  (t n : Nat) → (d : Nat → Nat) → 4≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[3,5,0] → False)

#check (_root_.Direct196Overflow.BThirteenZeroTwoExclusion.actual_six_ten_zero_impossible :
  (t n : Nat) → (d : Nat → Nat) → 4≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[6,10,0] → False)

#check (_root_.Direct196Overflow.BThirteenZeroTwoExclusion.actual_thirteen_zero_two_impossible :
  (t n : Nat) → (d : Nat → Nat) → 4≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[13,0,2] → False)

#print axioms Direct196Overflow.BThirteenZeroTwoExclusion.actual_three_five_zero_impossible
#print axioms Direct196Overflow.BThirteenZeroTwoExclusion.actual_six_ten_zero_impossible
#print axioms Direct196Overflow.BThirteenZeroTwoExclusion.actual_thirteen_zero_two_impossible

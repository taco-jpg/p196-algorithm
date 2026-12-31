import P196.Direct196Overflow.BSixteenSevenZero
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
set_option autoImplicit false

#check (_root_.Direct196Overflow.BSixteenSevenZero.actual_two_zero_seventeen_impossible :
  (t n : Nat) → (d : Nat → Nat) → 5≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[2,0,17] → False)

#check (_root_.Direct196Overflow.BSixteenSevenZero.actual_four_one_fifteen_impossible :
  (t n : Nat) → (d : Nat → Nat) → 5≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[4,1,15] → False)

#check (_root_.Direct196Overflow.BSixteenSevenZero.actual_eight_three_ten_impossible :
  (t n : Nat) → (d : Nat → Nat) → 5≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[8,3,10] → False)

#check (_root_.Direct196Overflow.BSixteenSevenZero.actual_sixteen_seven_zero_impossible :
  (t n : Nat) → (d : Nat → Nat) → 5≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[16,7,0] → False)

#check (_root_.Direct196Overflow.BSixteenSevenZero.actual_sixteen_seven_family_first_bit_one :
  (t n u v : Nat) → (d : Nat → Nat) → 5≤n → u<2 → v≤u →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[16,7+9*u,9*v] → u=1)

#print axioms Direct196Overflow.BSixteenSevenZero.actual_two_zero_seventeen_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_four_one_fifteen_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_eight_three_ten_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_sixteen_seven_zero_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_sixteen_seven_family_first_bit_one

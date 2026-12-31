import P196.Direct196Overflow.BThreeFourTenSaturated
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false

example : ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[6,5,9] →
    9≤columnSum d n 3 :=
  _root_.Direct196Overflow.BThreeFourTenSaturated.actual_six_five_nine_fourth_ge_nine

example : ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[12,10,18] →
    columnSum d n 3=18 :=
  _root_.Direct196Overflow.BThreeFourTenSaturated.actual_twelve_ten_eighteen_fourth_eq_eighteen

example : ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[3,4,10] →
    columnSum d n 3=18 :=
  _root_.Direct196Overflow.BThreeFourTenSaturated.actual_three_four_ten_fourth_eq_eighteen

example : ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[6,9,0] →
    False :=
  _root_.Direct196Overflow.BThreeFourTenSaturated.actual_six_nine_zero_impossible

example : ∀ (t n v : Nat) (d : Nat → Nat), v<2 →
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[12,18,v] →
    False :=
  _root_.Direct196Overflow.BThreeFourTenSaturated.actual_twelve_eighteen_small_impossible

#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_six_five_nine_fourth_ge_nine
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_twelve_ten_eighteen_fourth_eq_eighteen
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_three_four_ten_fourth_eq_eighteen
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_six_nine_zero_impossible
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_twelve_eighteen_small_impossible

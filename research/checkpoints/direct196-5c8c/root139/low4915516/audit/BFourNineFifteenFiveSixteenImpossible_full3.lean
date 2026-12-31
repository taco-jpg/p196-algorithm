import P196.Direct196Overflow.BFourNineFifteenFiveSixteenImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false

example
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[1,2,8,16,3]) : False :=
  Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_one_two_eight_sixteen_three_impossible t L d room can head

example
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[2,4,17,12,7]) : False :=
  Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_two_four_seventeen_twelve_seven_impossible t L d room can head

example
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[4,9,15,5,16]) : False :=
  Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_four_nine_fifteen_five_sixteen_impossible t L d room can head

#print axioms Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_one_two_eight_sixteen_three_impossible
#print axioms Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_two_four_seventeen_twelve_seven_impossible
#print axioms Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_four_nine_fifteen_five_sixteen_impossible

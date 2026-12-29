import P196.Direct196Overflow.BSevenElevenTenFourthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false

example : ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[7,11,10] →
    columnSum d n 3≤16 :=
  _root_.Direct196Overflow.BSevenElevenTenFourthBound.actual_seven_eleven_ten_fourth_le_sixteen

example : ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 3=[15,3,2] →
    columnSum d n 3≤14 :=
  _root_.Direct196Overflow.BSevenElevenTenFourthBound.actual_fifteen_three_two_fourth_le_fourteen

example : ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[15,3,2,16] →
    False :=
  _root_.Direct196Overflow.BSevenElevenTenFourthBound.actual_fifteen_three_two_sixteen_impossible

#print axioms Direct196Overflow.BSevenElevenTenFourthBound.actual_seven_eleven_ten_fourth_le_sixteen
#print axioms Direct196Overflow.BSevenElevenTenFourthBound.actual_fifteen_three_two_fourth_le_fourteen
#print axioms Direct196Overflow.BSevenElevenTenFourthBound.actual_fifteen_three_two_sixteen_impossible

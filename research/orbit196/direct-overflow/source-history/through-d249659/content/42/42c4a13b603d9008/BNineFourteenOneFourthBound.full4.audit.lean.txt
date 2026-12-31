import P196.Direct196Overflow.BNineFourteenOneFourthBound

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[2,8,10]) :
    2≤columnSum d n 3 :=
  _root_.Direct196Overflow.BNineFourteenOneFourthBound.actual_two_eight_ten_fourth_ge_two t n d can head

#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_two_eight_ten_fourth_ge_two

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[4,17,0]) :
    5≤columnSum d n 3 :=
  _root_.Direct196Overflow.BNineFourteenOneFourthBound.actual_four_seventeen_zero_fourth_ge_five t n d can head

#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_four_seventeen_zero_fourth_ge_five

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[9,14,1]) :
    10≤columnSum d n 3 :=
  _root_.Direct196Overflow.BNineFourteenOneFourthBound.actual_nine_fourteen_one_fourth_ge_ten t n d can head

#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_nine_fourteen_one_fourth_ge_ten

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[9,14,1,2]) : False :=
  _root_.Direct196Overflow.BNineFourteenOneFourthBound.actual_nine_fourteen_one_two_impossible t n d can head

#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_nine_fourteen_one_two_impossible

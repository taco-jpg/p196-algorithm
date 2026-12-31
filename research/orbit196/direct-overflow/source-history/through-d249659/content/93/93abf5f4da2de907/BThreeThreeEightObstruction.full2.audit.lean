import P196.Direct196Overflow.BThreeThreeEightObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,3,8]) : False :=
  BThreeThreeEightObstruction.actual_three_three_eight_impossible t n d can head

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,6,16]) : False :=
  BThreeThreeEightObstruction.actual_six_six_sixteen_impossible t n d can head

#print axioms Direct196Overflow.BThreeThreeEightObstruction.actual_three_three_eight_impossible
#print axioms Direct196Overflow.BThreeThreeEightObstruction.actual_six_six_sixteen_impossible

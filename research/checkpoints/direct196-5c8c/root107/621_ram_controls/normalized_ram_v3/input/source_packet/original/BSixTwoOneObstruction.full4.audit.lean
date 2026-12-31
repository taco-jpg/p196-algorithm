import P196.Direct196Overflow.BSixTwoOneObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
example (t n : Nat) (d : Nat → Nat) (room : 7≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[1,10,9]) :
    columnSum d n 3≤10 :=
  BSixTwoOneObstruction.actual_one_ten_nine_fourth_le_ten t n d room can head
example (t n : Nat) (d : Nat → Nat) (room : 7≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,1,0]) :
    columnSum d n 3≤2 :=
  BSixTwoOneObstruction.actual_three_one_zero_fourth_le_two t n d room can head
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,2,1]) : False :=
  BSixTwoOneObstruction.actual_six_two_one_impossible t n d can head
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,4,3]) : False :=
  BSixTwoOneObstruction.actual_twelve_four_three_impossible t n d can head
#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_one_ten_nine_fourth_le_ten
#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_three_one_zero_fourth_le_two
#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_six_two_one_impossible
#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_twelve_four_three_impossible

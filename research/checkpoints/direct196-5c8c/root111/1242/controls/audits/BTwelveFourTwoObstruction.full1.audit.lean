import P196.Direct196Overflow.BTwelveFourTwoObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,4,2]) : False :=
  BTwelveFourTwoObstruction.actual_twelve_four_two_impossible t n d can head
#print axioms Direct196Overflow.BTwelveFourTwoObstruction.actual_twelve_four_two_impossible

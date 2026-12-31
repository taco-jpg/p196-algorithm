import P196.Direct196Overflow.BActualFourEighteenFiveHighBlockAll
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[4,18,5,12,5,12,7]) :
    False :=
  Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible t n d can head
#print axioms Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible

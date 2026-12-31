import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
open Lychrel196 DecimalDigits FoldedDecimal SevenColumn SevenColumnProjection
set_option autoImplicit false
example :
    fastPrefixPredecessors [4,18,5,12,5,12,7]=[[2,9,2,16,2,6,3]] ∧
    fastPrefixPredecessors [2,9,2,16,2,6,3]=[[1,4,11,7,11,2,11]] ∧
    fastPrefixPredecessors [1,4,11,7,11,2,11]=
      [[10,3,17,9,1,1,9],[10,12,17,9,1,1,9]] :=
  Direct196Overflow.BActualFourEighteenFiveHighBlock.cached_high_block_rows
example (t n : Nat) (d : Nat → Nat)
    (clock : 3≤t) (room : 10≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[4,18,5,12,5,12,7]) :
    False :=
  Direct196Overflow.BActualFourEighteenFiveHighBlock.actual_four_eighteen_five_high_block_impossible t n d clock room can head
#print axioms Direct196Overflow.BActualFourEighteenFiveHighBlock.cached_high_block_rows
#print axioms Direct196Overflow.BActualFourEighteenFiveHighBlock.actual_four_eighteen_five_high_block_impossible

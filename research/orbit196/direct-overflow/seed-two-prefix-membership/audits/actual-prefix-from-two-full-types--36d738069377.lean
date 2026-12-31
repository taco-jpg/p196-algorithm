import P196.Direct196Overflow.ActualPrefixFromTwo
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Agent124.Forward
set_option autoImplicit false
example : Mem Agent124.FwdW3.fset [6,13,13] :=
  Direct196Overflow.ActualPrefixFromTwo.second_prefix_member
example (t L : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d L) (afterTwo : 2≤t) :
    4≤L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3) :=
  Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two t L d can afterTwo
#print axioms Direct196Overflow.ActualPrefixFromTwo.second_prefix_member
#print axioms Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two

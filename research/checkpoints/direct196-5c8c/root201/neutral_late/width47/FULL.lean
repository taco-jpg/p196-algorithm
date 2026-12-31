import P196.Direct196Overflow.BActualLateWidth
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false

example
    (t L : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d L) (late : 100≤t) : 47≤L :=
  Direct196Overflow.BActualLateWidth.actual_late_width t L d can late

#print axioms Direct196Overflow.BActualLateWidth.actual_late_width

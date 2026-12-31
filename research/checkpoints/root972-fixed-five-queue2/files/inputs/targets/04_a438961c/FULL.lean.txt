import P196.Direct196Overflow.COneAOneG46EighthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,2]) :
    columnSum d n 7≤4 :=
  Direct196Overflow.COneAOneG46EighthBound.actual_g46_eighth_bound t n d can head
#print axioms Direct196Overflow.COneAOneG46EighthBound.actual_g46_eighth_bound

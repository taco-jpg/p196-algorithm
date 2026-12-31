import P196.Direct196Overflow.COneAOneG47FirstLiveEighth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,2,8,9,8,9,6]) :
    columnSum d n 7≠1 :=
  Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one t n d can head
#print axioms Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one

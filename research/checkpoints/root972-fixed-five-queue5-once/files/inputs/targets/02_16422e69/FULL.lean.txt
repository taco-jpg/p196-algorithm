import P196.Direct196Overflow.COneAOneG47LastHeadNine
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,11,17,18,8,9,6])
    (one : columnSum d n 7=1) (nine : columnSum d n 8=9) : False :=
  Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible t n d can head one nine
#print axioms Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible

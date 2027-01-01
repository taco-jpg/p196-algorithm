import P196.Direct196Overflow.COneAOneG47FirstKZero
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) :
    columnSum d n 8≤12 :=
  Direct196Overflow.COneAOneG47FirstKZero.actual_first_k_zero_ninth_le_twelve t n d can head zero
#print axioms Direct196Overflow.COneAOneG47FirstKZero.actual_first_k_zero_ninth_le_twelve

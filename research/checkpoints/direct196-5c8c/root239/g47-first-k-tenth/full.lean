import P196.Direct196Overflow.COneAOneG47FirstKTenth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9) :
    columnSum d n 9=9 ∨ columnSum d n 9=17 ∨ columnSum d n 9=18 :=
  Direct196Overflow.COneAOneG47FirstKTenth.actual_first_k_zero_nine_tenth_cases t n d can head zero nine
#print axioms Direct196Overflow.COneAOneG47FirstKTenth.actual_first_k_zero_nine_tenth_cases

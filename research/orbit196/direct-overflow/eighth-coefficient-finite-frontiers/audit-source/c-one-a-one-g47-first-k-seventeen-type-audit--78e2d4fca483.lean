import P196.Direct196Overflow.COneAOneG47FirstKSeventeen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG47FirstKSeventeen
set_option autoImplicit false

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9) :
    columnSum d n 9≠17 :=
  Direct196Overflow.COneAOneG47FirstKSeventeen.actual_first_k_tenth_ne_seventeen t n d can head zero nine

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9)
    (high : 15≤columnSum d n 9) :
    columnSum d n 9=18 :=
  Direct196Overflow.COneAOneG47FirstKSeventeen.actual_first_k_tenth_eighteen t n d can head zero nine high

#print axioms Direct196Overflow.COneAOneG47FirstKSeventeen.actual_first_k_tenth_ne_seventeen
#print axioms Direct196Overflow.COneAOneG47FirstKSeventeen.actual_first_k_tenth_eighteen

import P196.Direct196Overflow.COneAOneG42LowKBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42LowKBound
set_option autoImplicit false
example (variant : Bool) :
    LowKHead variant = (if variant then [7,5,18,18,16,1,8] else [7,1,4,4,12,1,8]) := rfl
#print axioms Direct196Overflow.COneAOneG42LowKBound.LowKHead

example (variant : Bool) (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=LowKHead variant) :
    columnSum d n 7≤3 ∨ columnSum d n 7=9 :=
  Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound variant t n d can head
#print axioms Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound

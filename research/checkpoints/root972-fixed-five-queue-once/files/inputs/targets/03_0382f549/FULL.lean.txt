import P196.Direct196Overflow.COneAOneEighthNonzero
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.EighthBoundaryLift
set_option autoImplicit false

example (w : List Nat)
    (member : w ∈ fastPrefixPredecessors [1,7,7,8,14,14,9]) :
    liftCandidates w [1,7,7,8,14,14,9] [0] = [] :=
  Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty w member

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [1,7,7,8,14,14,9]) :
    columnSum d n 7 ≠ 0 :=
  Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero t n d can head

#print axioms Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty
#print axioms Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero

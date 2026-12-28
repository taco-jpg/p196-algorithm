import P196.Direct196Nongrowth.FirstJSixColumnImmediateKCuts

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateKCuts

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : excludedK.all (checkInitial rankTree 3) = true := checked_initials

example (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedK :=
  numeric196_after54_no_excluded_K t ht d L hd

example (p q : Word) (hp : p ∈ highJ)
    (hq : q ∈ SevenColumn.prefixPredecessors p) (hcut : q ∉ excludedK) :
    (p, q) ∈ survivorPairs :=
  surviving_predecessor p q hp hq hcut

example (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ highJ)
    (hq : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivorPairs :=
  numeric196_high_first_J_predecessor_supported t ht d L hd p hp hq

#print axioms Direct196Nongrowth.FirstJSixColumnImmediateKCuts.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateKCuts.checked_initials
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateKCuts.numeric196_after54_no_excluded_K
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateKCuts.surviving_predecessor
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateKCuts.numeric196_high_first_J_predecessor_supported

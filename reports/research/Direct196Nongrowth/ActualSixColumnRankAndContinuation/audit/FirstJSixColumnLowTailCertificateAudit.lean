import P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnLowTailCertificate

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : excludedJ.all (checkInitial rankTree 4) = true := checked_initials
example (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedJ :=
  numeric196_after55_no_low_first_J t ht d L hd

#print axioms Direct196Nongrowth.FirstJSixColumnLowTailCertificate.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnLowTailCertificate.checked_initials
#print axioms Direct196Nongrowth.FirstJSixColumnLowTailCertificate.numeric196_after55_no_low_first_J

import P196.Direct196Nongrowth.FirstJSixColumnImmediateOCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateOCuts
set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : excludedO.all (checkInitial rankTree 4) = true := checked_initials

example (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedO :=
  numeric196_after55_no_excluded_O t ht d L hd

example (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ sevenNTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingNOPairs :=
  numeric196_N_predecessor_supported t ht d L hd p hp hpred

#print axioms Direct196Nongrowth.FirstJSixColumnImmediateOCuts.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateOCuts.checked_initials
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateOCuts.numeric196_after55_no_excluded_O
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateOCuts.numeric196_N_predecessor_supported

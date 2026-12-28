import P196.Direct196Nongrowth.FirstJSixColumnImmediateNCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateNCuts
set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : excludedN.all (checkInitial rankTree 5) = true := checked_initials

example (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedN :=
  numeric196_after56_no_excluded_N t ht d L hd

example (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ sevenMTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingMNPairs :=
  numeric196_M_predecessor_supported t ht d L hd p hp hpred

#print axioms Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_initials
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateNCuts.numeric196_after56_no_excluded_N
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateNCuts.numeric196_M_predecessor_supported

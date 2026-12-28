import P196.Direct196Nongrowth.FirstJSixColumnImmediateMCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateMCuts
set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : excludedM.all (checkInitial rankTree 4) = true := checked_initials

example (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedM :=
  numeric196_after55_no_excluded_M t ht d L hd

example (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ twoLTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingLMPairs :=
  numeric196_L_predecessor_supported t ht d L hd p hp hpred

#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.checked_initials
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.numeric196_after55_no_excluded_M
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateMCuts.numeric196_L_predecessor_supported

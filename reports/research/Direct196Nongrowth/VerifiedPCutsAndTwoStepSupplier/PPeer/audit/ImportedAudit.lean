import P196.Direct196Nongrowth.FirstJSixColumnImmediatePCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediatePCuts
set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : excludedP.all (checkInitial rankTree 3) = true := checked_initials

example (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedP :=
  numeric196_after54_no_excluded_P t ht d L hd

example (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ twentyThreeOTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingOPPairs :=
  numeric196_O_predecessor_supported t ht d L hd p hp hpred

#print axioms Direct196Nongrowth.FirstJSixColumnImmediatePCuts.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnImmediatePCuts.checked_initials
#print axioms Direct196Nongrowth.FirstJSixColumnImmediatePCuts.numeric196_after54_no_excluded_P
#print axioms Direct196Nongrowth.FirstJSixColumnImmediatePCuts.numeric196_O_predecessor_supported

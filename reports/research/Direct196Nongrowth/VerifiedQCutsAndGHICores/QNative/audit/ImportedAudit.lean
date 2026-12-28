import P196.Direct196Nongrowth.FirstJSixColumnImmediateQCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateQCuts
set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : excludedQ.all (checkInitial rankTree 2) = true := checked_initials

example (t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedQ :=
  numeric196_after53_no_excluded_Q t ht d L hd

example (t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ fortyThreePTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingPQPairs :=
  numeric196_P_predecessor_supported t ht d L hd p hp hpred

#print axioms Direct196Nongrowth.FirstJSixColumnImmediateQCuts.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateQCuts.checked_initials
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateQCuts.numeric196_after53_no_excluded_Q
#print axioms Direct196Nongrowth.FirstJSixColumnImmediateQCuts.numeric196_P_predecessor_supported

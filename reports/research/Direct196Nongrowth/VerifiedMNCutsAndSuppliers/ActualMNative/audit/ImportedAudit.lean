import P196.Direct196Nongrowth.FirstJSixColumnActualMSupplier

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.FirstJSixColumnImmediateMCuts
open Direct196Nongrowth.FirstJSixColumnActualMSupplier

example
    (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ twoLTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingLMPairs ∧
      columnSum e N 0 = 16 ∧ carry (columnSum e N) N = 1 ∧ N + 1 = L :=
  numeric196_L_has_growing_M t ht d L hd hL hTarget

#print axioms Direct196Nongrowth.FirstJSixColumnActualMSupplier.numeric196_L_has_growing_M

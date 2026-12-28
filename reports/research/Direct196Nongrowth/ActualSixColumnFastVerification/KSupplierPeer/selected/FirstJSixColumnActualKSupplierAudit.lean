import P196.Direct196Nongrowth.FirstJSixColumnActualKSupplier

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.FirstJSixColumnImmediateKCuts
open Direct196Nongrowth.FirstJSixColumnActualKSupplier

example
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hJ : wordPrefix (columnSum d L) 6 ∈ highJ) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivorPairs ∧
      columnSum e N 0 = 15 ∧ carry (columnSum e N) N = 1 ∧ N + 1 = L :=
  numeric196_first_J_has_growing_K t ht d L hd hL hJ

#print axioms Direct196Nongrowth.FirstJSixColumnActualKSupplier.numeric196_first_J_has_growing_K

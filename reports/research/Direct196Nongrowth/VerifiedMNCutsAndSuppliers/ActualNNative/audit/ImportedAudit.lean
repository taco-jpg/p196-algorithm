import P196.Direct196Nongrowth.FirstJSixColumnActualNSupplier

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.FirstJSixColumnImmediateNCuts
open Direct196Nongrowth.FirstJSixColumnActualNSupplier

example
    (t : Nat) (ht : 57 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ sevenMTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingMNPairs ∧
      columnSum e N 0 = 8 ∧ carry (columnSum e N) N = 0 ∧ N = L :=
  numeric196_M_has_nongrowing_N t ht d L hd hL hTarget

#print axioms Direct196Nongrowth.FirstJSixColumnActualNSupplier.numeric196_M_has_nongrowing_N

import P196.Direct196Nongrowth.FirstJSixColumnActualOSupplier

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateOCuts
open Direct196Nongrowth.FirstJSixColumnActualOSupplier
set_option autoImplicit false

example
    (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ sevenNTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingNOPairs ∧
      ((columnSum e N 0 = 4 ∧ carry (columnSum e N) N = 0 ∧ N = L) ∨
       (columnSum e N 0 = 17 ∧ carry (columnSum e N) N = 1 ∧ N + 1 = L)) :=
  numeric196_N_has_mixed_O t ht d L hd hL hTarget

#print axioms Direct196Nongrowth.FirstJSixColumnActualOSupplier.numeric196_N_has_mixed_O

import P196.Direct196Nongrowth.FirstJSixColumnActualQSupplier

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateQCuts
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ fortyThreePTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingPQPairs ∧
      ((columnSum d L 0 = 13 ∧ columnSum e N 0 = 6 ∧
          carry (columnSum e N) N = 0 ∧ N = L) ∨
       (columnSum d L 0 = 8 ∧ columnSum e N 0 = 4 ∧
          carry (columnSum e N) N = 0 ∧ N = L) ∨
       (columnSum d L 0 = 8 ∧ columnSum e N 0 = 17 ∧
          carry (columnSum e N) N = 1 ∧ N + 1 = L ∧
          (wordPrefix (columnSum d L) 6 = [8,14,13,6,16,7] ∨
           wordPrefix (columnSum d L) 6 = [8,14,13,9,4,2]))) := by
  exact Direct196Nongrowth.FirstJSixColumnActualQSupplier.numeric196_P_has_mixed_Q t ht d L hd hL hTarget

#print axioms Direct196Nongrowth.FirstJSixColumnActualQSupplier.numeric196_P_has_mixed_Q

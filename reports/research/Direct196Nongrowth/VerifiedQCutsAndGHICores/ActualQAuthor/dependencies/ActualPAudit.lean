import P196.Direct196Nongrowth.FirstJSixColumnActualPSupplier

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth
open Direct196Nongrowth.FirstJSixColumnImmediatePCuts
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ twentyThreeOTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingOPPairs ∧
      ((columnSum d L 0 = 4 ∧ columnSum e N 0 = 13 ∧
          carry (columnSum e N) N = 1 ∧ N + 1 = L) ∨
       (columnSum d L 0 = 17 ∧ columnSum e N 0 = 8 ∧
          carry (columnSum e N) N = 0 ∧ N = L)) := by
  exact Direct196Nongrowth.FirstJSixColumnActualPSupplier.numeric196_O_has_mixed_P t ht d L hd hL hTarget

example
    (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 8 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ FirstJSixColumnImmediateOCuts.sevenNTargets) :
    ∃ e N p M, Canonical (orbit 196 (t - 1)) e N ∧
      Canonical (orbit 196 (t - 2)) p M ∧
      7 ≤ N ∧ 6 ≤ M ∧
      nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈
        FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
      wordPrefix (columnSum e N) 6 ∈ twentyThreeOTargets ∧
      ((columnSum e N 0 = 4 ∧ carry (columnSum e N) N = 0 ∧ N = L) ∨
       (columnSum e N 0 = 17 ∧ carry (columnSum e N) N = 1 ∧ N + 1 = L)) ∧
      nextWidth (columnSum p M) M = N ∧
      (∀ i, i < N → nextColumns (columnSum p M) M i = columnSum e N i) ∧
      wordPrefix (columnSum p M) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum e N) 6) ∧
      (wordPrefix (columnSum e N) 6, wordPrefix (columnSum p M) 6) ∈ survivingOPPairs ∧
      ((columnSum e N 0 = 4 ∧ columnSum p M 0 = 13 ∧
          carry (columnSum p M) M = 1 ∧ M + 1 = N) ∨
       (columnSum e N 0 = 17 ∧ columnSum p M 0 = 8 ∧
          carry (columnSum p M) M = 0 ∧ M = N)) ∧
      M + 1 = L := by
  exact Direct196Nongrowth.FirstJSixColumnActualPSupplier.numeric196_N_has_two_step_P t ht d L hd hL hTarget

#print axioms Direct196Nongrowth.FirstJSixColumnActualPSupplier.numeric196_O_has_mixed_P
#print axioms Direct196Nongrowth.FirstJSixColumnActualPSupplier.numeric196_N_has_two_step_P

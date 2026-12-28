import P196.Direct196Nongrowth.FirstJSixColumnActualLSupplier
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnActualLSupplier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example : savedRows.all (fun row =>
    (SevenColumn.fastPrefixPredecessors row.1).all
      (fun q => decide (q ∈ row.2))) = true :=
  checked_coverage

example
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hK : wordPrefix (columnSum d L) 6 ∈ threeKTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈
        survivingKLPairs ∧
      columnSum e N 0 = 7 ∧ carry (columnSum e N) N = 0 ∧ N = L := by
  exact numeric196_growing_K_has_nongrowing_L t ht d L hd hL hK

#print axioms Direct196Nongrowth.FirstJSixColumnActualLSupplier.checked_coverage
#print axioms Direct196Nongrowth.FirstJSixColumnActualLSupplier.numeric196_growing_K_has_nongrowing_L

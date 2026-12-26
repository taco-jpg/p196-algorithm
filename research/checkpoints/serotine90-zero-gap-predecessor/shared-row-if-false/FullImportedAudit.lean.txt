import P196Research82.Source35OriginalRowIdentification

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification

set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical n e W) :
    SamePhysicalRow d e L W := by
  exact @canonical_same_physical_row n d e L W hd he

example
    (T L W : Nat) (q r x y : Nat → Nat)
    (hT : 18 ≤ T) (hW : 4 ≤ W)
    (hOld : DonorRows T L q)
    (hr : Canonical (orbit 196 ((T-18)+1)) r W)
    (hx : Canonical (orbit 196 ((T-18)+2)) x (W+1))
    (hy : Canonical (orbit 196 ((T-18)+3)) y (W+1))
    (hXZero : columnSum x (W+1) 0 = 1)
    (hXNG : carry (columnSum x (W+1)) (W+1) = 0)
    (hRX : ∀ j, j < W+1 →
      nextColumns (columnSum r W) W j = columnSum x (W+1) j)
    (hXY : ∀ j, j < W+1 →
      nextColumns (columnSum x (W+1)) (W+1) j = columnSum y (W+1) j) :
    DonorRows T L q ∧
    ∃ z dy dx a : Nat → Nat, ∃ u v w H : Nat,
      DonorNongrowingRows T L q z dy dx a u v w H ∧
      L = W+1 ∧
      SamePhysicalRow a r (L-1) W ∧
      SamePhysicalRow dx x L (W+1) ∧
      SamePhysicalRow dy y L (W+1) ∧
      carry (columnSum r W) W = 1 ∧
      nextWidth (columnSum r W) W = W+1 ∧
      carry (columnSum y (W+1)) (W+1) = 0 ∧
      nextWidth (columnSum y (W+1)) (W+1) = W+1 ∧
      wordPrefix (columnSum x (W+1)) 4 = [1,5,10,6] ∧
      wordPrefix (columnSum y (W+1)) 4 = [2,11,0,13] ∧
      (∀ j, j < W+1 → extended (columnSum r W) W j = x j) ∧
      (∀ j, j < W+1 → output (columnSum x (W+1)) j = y j) ∧
      (∀ j, j < W+1 →
        nextColumns (columnSum r W) W j = columnSum x (W+1) j) ∧
      (∀ j, j < W+1 →
        nextColumns (columnSum x (W+1)) (W+1) j = columnSum y (W+1) j) := by
  exact @same_source35_original_rows T L W q r x y hT hW hOld hr hx hy hXZero hXNG hRX hXY

#print axioms canonical_same_physical_row
#print axioms same_source35_original_rows

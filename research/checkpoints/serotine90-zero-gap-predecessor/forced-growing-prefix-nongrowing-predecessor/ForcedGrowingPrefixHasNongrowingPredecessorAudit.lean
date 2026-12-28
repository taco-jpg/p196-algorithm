import P196.Direct196Nongrowth.ForcedGrowingPrefixHasNongrowingPredecessor

/-! Full12 imported statement and ordered application. Source-only:
neither this audit nor its certificate dependency has been compiled here. -/
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 SevenColumnProjection

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d c : Nat → Nat) (L M : Nat)
    (hd : Canonical (orbit n (t - 1)) d L)
    (hc : Canonical (orbit n t) c M) (hL : 6 ≤ L)
    (hWord : wordPrefix (columnSum c M) 5 = [14,2,9,9,14] ∨
      wordPrefix (columnSum c M) 5 = [14,2,9,9,9]) :
    carry (columnSum d L) L = 0 ∧ M = L ∧
    (∀ i, i < M → nextColumns (columnSum d L) L i = columnSum c M i) ∧
    columnSum d L 0 = 7 ∧ columnSum d L 1 = 1 ∧
    columnSum d L 2 = 4 ∧ columnSum d L 3 = 9 ∧
    carry (columnSum d L) 1 = 0 ∧ carry (columnSum d L) 2 = 0 ∧
    carry (columnSum d L) 3 = 0 ∧ carry (columnSum d L) 4 = 0 ∧
    backCarry (columnSum d L) L 1 = 0 ∧ backCarry (columnSum d L) L 2 = 0 ∧
    backCarry (columnSum d L) L 3 = 1 ∧ backCarry (columnSum d L) L 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum d L 4 = 17 ∧
        carry (columnSum d L) 5 = 1 ∧ backCarry (columnSum d L) L 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum d L 4 = 9 ∧
        carry (columnSum d L) 5 = 0 ∧ backCarry (columnSum d L) L 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum d L 4 = 14 ∧
        carry (columnSum d L) 5 = 1 ∧ backCarry (columnSum d L) L 5 = 1)) :=
  P196.Direct196Nongrowth.ForcedGrowingPrefixHasNongrowingPredecessor.forced_growing_prefix_has_nongrowing_predecessor
    n t hn ht d c L M hd hc hL hWord

#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixHasNongrowingPredecessor.forced_growing_prefix_has_nongrowing_predecessor

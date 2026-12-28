import P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing

/-! Full12 imported type and application; source-only pending native compilation. -/
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 SevenColumnProjection

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (c b : Nat → Nat) (M K : Nat)
    (hc : Canonical (orbit n (t - 1)) c M)
    (hb : Canonical (orbit n t) b K) (hM : 6 ≤ M)
    (hWord : wordPrefix (columnSum b K) 5 = [5,7,12,9,4] ∨
      wordPrefix (columnSum b K) 5 = [5,7,12,9,9]) :
    carry (columnSum c M) M = 1 ∧ K = M + 1 ∧
    (∀ i, i < K → nextColumns (columnSum c M) M i = columnSum b K i) ∧
    columnSum c M 0 = 14 ∧ columnSum c M 1 = 2 ∧
    columnSum c M 2 = 9 ∧ columnSum c M 3 = 9 ∧
    ((columnSum b K 4 = 4 ∧ columnSum c M 4 = 14) ∨
      (columnSum b K 4 = 9 ∧ columnSum c M 4 = 9)) ∧
    carry (columnSum c M) 3 = 0 ∧ backCarry (columnSum c M) M 3 = 1 ∧
    backCarry (columnSum b K) K 3 = 0 ∧
    nextColumns (columnSum b K) K 3 ≠ 0 :=
  P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing.two_earlier_prefixes_forced_growing
    n t hn ht c b M K hc hb hM hWord

#print axioms P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing.two_earlier_prefixes_forced_growing

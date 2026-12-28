import P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing

/-! Complete imported applications. Source-only until kernel compilation. -/
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
open P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing
set_option autoImplicit false

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (c b : Nat → Nat) (M K : Nat)
    (hc : Canonical (orbit n (t - 1)) c M)
    (hb : Canonical (orbit n t) b K)
    (hK : 4 ≤ K)
    (hPrefix : columnSum b K 0 = 5 ∧ columnSum b K 1 = 7 ∧
      columnSum b K 2 = 12 ∧ columnSum b K 3 = 9) :
    carry (columnSum c M) M = 1 ∧ K = M + 1 ∧
    (∀ i, i < K → nextColumns (columnSum c M) M i = columnSum b K i) ∧
    columnSum c M 0 = 14 ∧ columnSum c M 1 = 2 ∧
    columnSum c M 2 = 9 ∧ columnSum c M 3 = 9 ∧
    carry (columnSum c M) 3 = 0 ∧ backCarry (columnSum c M) M 3 = 1 ∧
    backCarry (columnSum b K) K 3 = 0 ∧
    nextColumns (columnSum b K) K 3 ≠ 0 :=
  four_column_prefix_forces_growth n t hn ht c b M K hc hb hK hPrefix

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 4 ≤ L)
    (hPrefix : columnSum d L 0 = 10 ∧ columnSum d L 1 = 15 ∧
      columnSum d L 2 = 5 ∧ columnSum d L 3 = 0) : False :=
  numeric_no_prefix_ten_fifteen_five_zero n t hn ht d L hd hL hPrefix

#print axioms P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing.four_column_prefix_forces_growth
#print axioms P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing.numeric_no_prefix_ten_fifteen_five_zero

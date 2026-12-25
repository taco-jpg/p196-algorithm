import P196.Actual196NongrowthAdjacency.GrowingThirteenLateWidthEleven

/-! Fully expanded intended public type. UNCOMPILED audit candidate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenLateWidthEleven.numeric_after_ten_growing_thirteen_width_eleven :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 10 ≤ t)
    (p : Nat → Nat) (W a b c : Nat)
    (_hp : Canonical (orbit n (t - 2)) p W)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_h0 : columnSum p W 0 = 13)
    (_h1 : columnSum p W 1 = 5 + 9 * a)
    (_h2 : columnSum p W 2 = 5 + 9 * b)
    (_h3 : columnSum p W 3 = 3 + 9 * c),
    11 ≤ W)

#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenLateWidthEleven.numeric_after_ten_growing_thirteen_width_eleven

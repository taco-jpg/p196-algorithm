import P196.Actual196NongrowthAdjacency.GrowingThirteenSecondHighWidthTwelve

/- UNCOMPILED expanded intended-type audit. No native acceptance is claimed. -/
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenSecondHighWidthTwelve.numeric_after_six_growing_thirteen_second_high_width_twelve :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 6 ≤ t)
    (p : Nat → Nat) (W c : Nat)
    (_hp : Canonical (orbit n (t - 2)) p W) (_hc : c ≤ 1)
    (_h0 : columnSum p W 0 = 13) (_h1 : columnSum p W 1 = 5)
    (_h2 : columnSum p W 2 = 14) (_h3 : columnSum p W 3 = 3 + 9 * c),
    12 ≤ W)
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenSecondHighWidthTwelve.numeric_after_six_growing_thirteen_second_high_width_twelve

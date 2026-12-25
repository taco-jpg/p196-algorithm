import P196.Actual196NongrowthAdjacency.GrowingThirteenFourCases

-- Complete expanded intended type; one uncompiled public endpoint.
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenFourCases.numeric_after_six_growing_thirteen_four_cases :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 6 ≤ t)
    (p : Nat → Nat) (W a b c : Nat)
    (_hp : Canonical (orbit n (t - 2)) p W)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_h0 : columnSum p W 0 = 13)
    (_h1 : columnSum p W 1 = 5 + 9 * a)
    (_h2 : columnSum p W 2 = 5 + 9 * b)
    (_h3 : columnSum p W 3 = 3 + 9 * c),
    9 ≤ W ∧ 1 ≤ b + c ∧ (a = 1 → b = 1 ∧ c = 1))

#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenFourCases.numeric_after_six_growing_thirteen_four_cases

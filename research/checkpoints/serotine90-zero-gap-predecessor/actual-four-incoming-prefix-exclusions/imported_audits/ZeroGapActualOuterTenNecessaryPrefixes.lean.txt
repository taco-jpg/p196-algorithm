import P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes

set_option autoImplicit false

#check @P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes.actual196_outer_ten_necessary_prefix_cases

example
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5 ∨ columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 0 ∨ columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9 ∨ columnSum d L 3 = 18) :
    OuterTenNecessaryPrefixCases (columnSum d L) ∧
      (5 ≤ L →
        columnSum d L 1 = 5 →
        columnSum d L 2 = 0 →
        columnSum d L 3 = 9 →
        columnSum d L 4 ≠ 0) := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes.actual196_outer_ten_necessary_prefix_cases k d L hk hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes.actual196_outer_ten_necessary_prefix_cases

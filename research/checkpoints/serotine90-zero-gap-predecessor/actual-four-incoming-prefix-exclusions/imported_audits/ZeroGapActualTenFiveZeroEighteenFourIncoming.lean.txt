import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming

set_option autoImplicit false

#check @P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming.four_reverse_add_ten_five_zero_eighteen_impossible

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 18) : False := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming.four_reverse_add_ten_five_zero_eighteen_impossible n d L hn hd hL h0 h1 h2 h3

#check @P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming.actual196_ten_five_zero_eighteen_impossible

example
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 18) : False := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming.actual196_ten_five_zero_eighteen_impossible k d L hk hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming.four_reverse_add_ten_five_zero_eighteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming.actual196_ten_five_zero_eighteen_impossible

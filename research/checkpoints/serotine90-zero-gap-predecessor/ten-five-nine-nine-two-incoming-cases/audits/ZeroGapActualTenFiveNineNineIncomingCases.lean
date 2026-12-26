import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases

set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 2) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalTwoIncoming n d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases.two_reverse_add_ten_five_nine_nine_cases n d L hn hd hL h0 h1 h2 h3

example
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 2 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalTwoIncoming (orbit 196 (k-2)) d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases.actual196_ten_five_nine_nine_cases k d L hk hd hL h0 h1 h2 h3

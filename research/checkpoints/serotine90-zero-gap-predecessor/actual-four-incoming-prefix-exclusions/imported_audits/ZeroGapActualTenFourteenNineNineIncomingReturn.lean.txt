import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenNineNineIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn
set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncoming n d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn.four_reverse_add_ten_fourteen_nine_nine_return n d L hn hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn.four_reverse_add_ten_fourteen_nine_nine_return

example
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncoming (orbit 196 (k-4)) d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn.actual196_ten_fourteen_nine_nine_return k d L hk hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn.actual196_ten_fourteen_nine_nine_return


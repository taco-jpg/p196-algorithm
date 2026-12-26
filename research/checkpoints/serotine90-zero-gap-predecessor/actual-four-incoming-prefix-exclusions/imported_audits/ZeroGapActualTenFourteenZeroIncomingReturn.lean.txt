import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn

namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn.Audit

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn

set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 9 ∨ columnSum d L 3 = 18) :
    CanonicalFourIncoming n d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn.four_reverse_add_ten_fourteen_zero_return n d L hn hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn.four_reverse_add_ten_fourteen_zero_return

example
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 9 ∨ columnSum d L 3 = 18) :
    CanonicalFourIncoming (orbit 196 (k-4)) d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn.actual196_ten_fourteen_zero_return k d L hk hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn.actual196_ten_fourteen_zero_return

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn.Audit

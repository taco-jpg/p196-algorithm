import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn

namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn.Audit

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroNineIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn

set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncoming n d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn.four_reverse_add_ten_five_zero_nine_return n d L hn hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn.four_reverse_add_ten_five_zero_nine_return

example
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncoming (orbit 196 (k-4)) d L := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn.actual196_ten_five_zero_nine_return k d L hk hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn.actual196_ten_five_zero_nine_return

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn.Audit

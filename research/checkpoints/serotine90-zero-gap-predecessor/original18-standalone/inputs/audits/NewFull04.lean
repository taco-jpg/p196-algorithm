import P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

example
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 5)
    (h1 : columnSum d L 1 = 2)
    (h2 : columnSum d L 2 = 7)
    (h3 : columnSum d L 3 = 14) :
    columnSum d L 4 ≠ 14 := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion.actual196_five_two_seven_fourteen_fifth_ne_fourteen k d L hd hL h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion.actual196_five_two_seven_fourteen_fifth_ne_fourteen

example
    (k : Nat) (r : Nat → Nat) (W : Nat)
    (hr : Canonical (orbit 196 k) r W) (hW : 5 ≤ W)
    (h0 : columnSum r W 0 = 10)
    (h1 : columnSum r W 1 = 4)
    (h2 : columnSum r W 2 = 15)
    (h3 : columnSum r W 3 = 9)
    (h4 : columnSum r W 4 = 9 ∨ columnSum r W 4 = 10) :
    ∃ d : Nat → Nat,
      Canonical (orbit 196 (k-1)) d W ∧
      Admissible W (columnSum d W) ∧
      carry (columnSum d W) W = 0 ∧
      nextWidth (columnSum d W) W = W ∧
      (∀ i, i < W → nextColumns (columnSum d W) W i = columnSum r W i) ∧
      [columnSum d W 0, columnSum d W 1,
        columnSum d W 2, columnSum d W 3] = [5,2,7,9] ∧
      [carry (columnSum d W) 0, carry (columnSum d W) 1,
        carry (columnSum d W) 2, carry (columnSum d W) 3,
        carry (columnSum d W) 4] = [0,0,0,0,0] ∧
      [carry (columnSum d W) W, carry (columnSum d W) (W-1),
        carry (columnSum d W) (W-2), carry (columnSum d W) (W-3),
        carry (columnSum d W) (W-4)] = [0,0,0,1,1] := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion.actual196_ten_four_fifteen_nine_small_fifth_incoming_nine k r W hr hW h0 h1 h2 h3 h4

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion.actual196_ten_four_fifteen_nine_small_fifth_incoming_nine

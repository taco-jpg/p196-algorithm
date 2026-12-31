import P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry
open P196.Actual196NongrowthAdjacency
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingHistory
open P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory
set_option autoImplicit false

example
    (t L X : Nat) (d : Nat → Nat)
    (history : EarlierHistory t L X d) :
    TenFifteenNineNineHighFifth.IncomingHistory t L X d :=
  earlier_history_preserves_incoming t L X d history

example
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (history : TenFifteenNineNineHighFifth.IncomingHistory t L X d) :
    EarlierHistory t L X d :=
  refine_supplied_incoming t L X d hL history

example
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[10,15,9,9,X])
    (choice : X=7 ∨ X=8) : EarlierHistory t L X d :=
  actual_ten_fifteen_nine_nine_exact_earlier_history t L X d hL can word choice

example (t L X : Nat) (d : Nat → Nat) :
    EarlierHistory t L X d = (
  TenFifteenNineNineHighFifth.IncomingHistory t L X d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [10,15,9,9,X] (wordPrefix (columnSum e K) 5) 0 0 ∧
    wordPrefix (columnSum e K) 5=[5,7,9,14,13] ∧
    FiveSevenNineFourteenEarlierHistory (t-1) K e ∧
    FifthGrowingHistory (t-1) K e) := rfl

#print EarlierHistory
#print TenFifteenNineNineHighFifth.IncomingHistory
#print FifthGrowingHistory
#print Actual196TwoFourteenOuterAncestry.FiveSevenNineFourteenEarlierHistory
#print axioms P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory.earlier_history_preserves_incoming
#print axioms P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory.refine_supplied_incoming
#print axioms P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory.actual_ten_fifteen_nine_nine_exact_earlier_history

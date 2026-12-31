import P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


open P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode

example
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (word : wordPrefix (nextColumns q K) 3=[4,17,18]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.supplied_four_seventeen_eighteen_impossible q K ad room word

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.supplied_four_seventeen_eighteen_impossible

example
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[4,17,18]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.actual_four_seventeen_eighteen_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.actual_four_seventeen_eighteen_impossible

example
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[9,15,18]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.actual_nine_fifteen_eighteen_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.actual_nine_fifteen_eighteen_impossible

example
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[10,5,15]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      wordPrefix (columnSum e K) 3=[5,2,17] ∧
      NoOverflow [10,5,15] (wordPrefix (columnSum e K) 3) 0 0 := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.actual_ten_five_fifteen_nongrowing_predecessor t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode.actual_ten_five_fifteen_nongrowing_predecessor

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    PreviousColumnRow t L d e K mode =
      (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = mode) := rfl

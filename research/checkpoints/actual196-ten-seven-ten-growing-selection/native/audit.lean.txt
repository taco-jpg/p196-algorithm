import P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,3,15]) : False :=
  P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_five_three_fifteen_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_five_three_fifteen_impossible

example
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,7,1]) : False :=
  P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_seven_one_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_seven_one_impossible

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,16,1]) : False :=
  P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_sixteen_one_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_sixteen_one_impossible

example
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,7,10]) :
    ∃ (e : Nat → Nat) (K b : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 5≤K ∧ b<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[9,17,2+9*b] ∧
      OverflowTail [7,10] (segment (columnSum e K) 1 2) 9 0 1 :=
  P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_seven_ten_growing_history k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_seven_ten_growing_history


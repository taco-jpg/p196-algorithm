import P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000


example
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[7,4,1]) : False :=
  P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection.actual196_seven_four_one_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection.actual196_seven_four_one_impossible

example
    (k W p z : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hp : p<2) (hz : z<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,8+9*p,3+9*z]) :
    p=1 ∧ z=0 ∧ ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K=W ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[7,8,11] :=
  P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection.actual196_fourteen_eight_three_selected_predecessor k W p z d hW hp hz hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection.actual196_fourteen_eight_three_selected_predecessor

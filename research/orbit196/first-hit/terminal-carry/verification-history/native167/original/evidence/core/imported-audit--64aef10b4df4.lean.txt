import P196.Actual196TenNineOneTwoGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn (OverflowTail)
open Actual196TenNineOneTwoGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,9,1,2]) :
    0<t ∧ 8≤L ∧ ∃ (e : Nat → Nat) (K z n : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧ z<2 ∧ n<2 ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[9,9,11,9*z] ∧
      OverflowTail [9,1,2] (segment (columnSum e K) 1 3) 9 0 1 ∧
      SevenColumn.carry (9*z) 1=z ∧ SevenColumn.carry (9*z) n=z := by
  exact actual_ten_nine_one_two_growing_history t L d hL hd hp

#check Actual196TenNineOneTwoGrowingHistory.actual_ten_nine_one_two_growing_history
#print axioms Actual196TenNineOneTwoGrowingHistory.actual_ten_nine_one_two_growing_history

#check @Actual196TenNineOneTwoGrowingHistory.actual_ten_nine_one_two_growing_history

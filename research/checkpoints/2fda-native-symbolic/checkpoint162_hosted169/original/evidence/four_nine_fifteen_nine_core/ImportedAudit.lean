import P196.Actual196FourNineFifteenNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroAOne
open Actual196FourNineFifteenNineHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,9,15,9]) :
    6≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[2,4,17,14] ∧
      NoOverflow [4,9,15,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      ∃ (f : Nat → Nat) (H : Nat),
        SameNongrowingFourStep (t-1) K e f H [2,4,17,14] [1,2,8,17] ∧
        6≤H ∧ OneTwoEightSeventeenEarlierHistory ((t-1)-1) H f) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[13,5,9,9] ∧
      OverflowTail [9,15,9] (segment (columnSum e K) 1 3) 13 1 1)) := by
  exact Actual196FourNineFifteenNineHistory.actual_four_nine_fifteen_nine_history t L d hL hd hp

#check Actual196FourNineFifteenNineHistory.actual_four_nine_fifteen_nine_history
#print axioms Actual196FourNineFifteenNineHistory.actual_four_nine_fifteen_nine_history

#check @Actual196FourNineFifteenNineHistory.actual_four_nine_fifteen_nine_history

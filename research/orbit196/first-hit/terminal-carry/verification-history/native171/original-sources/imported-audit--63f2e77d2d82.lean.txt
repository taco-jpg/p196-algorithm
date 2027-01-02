import P196.Actual196SixTwelveFourteenNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196SixTwelveFourteenNineHistory

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,12,14,9]) :
    0<t ∧ 7≤L ∧ wordPrefix (columnSum d L) 4=[6,12,14,9] ∧
    ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[3,6,7,4] ∧
      NoOverflow [6,12,14,9] (wordPrefix (columnSum e K) 4) 0 0) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[15,6,17,10] ∧
      OverflowTail [12,14,9] (segment (columnSum e K) 1 3) 15 1 1 ∧
      ∃ (n : Nat) (f : Nat → Nat) (J : Nat),
        n<2 ∧ SevenColumn.carry 6 1=0 ∧ SevenColumn.carry 17 0=1 ∧
        SevenColumn.carry 10 1=1 ∧ SevenColumn.carry 10 n=1 ∧
        6≤J ∧ (t-1)-1<t-1 ∧
        SameNongrowingFourStep (t-1) K e f J [15,6,17,10] [7,13,8,5])) := by
  exact Actual196SixTwelveFourteenNineHistory.actual_six_twelve_fourteen_nine_history t L d hL hd hp

#check Actual196SixTwelveFourteenNineHistory.actual_six_twelve_fourteen_nine_history
#print axioms Actual196SixTwelveFourteenNineHistory.actual_six_twelve_fourteen_nine_history

#check @Actual196SixTwelveFourteenNineHistory.actual_six_twelve_fourteen_nine_history

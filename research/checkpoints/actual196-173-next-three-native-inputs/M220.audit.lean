import Lean
import P196.Actual196NongrowthAdjacency.FourteenTwoSevenSixIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterAncestry
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false

example
    (k W a b c : Nat) (d : Nat → Nat) (hW : 6 ≤ W)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [14,2+9*a,7+9*b,6+9*c]) :
    0 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      6 ≤ L ∧ L = W ∧ nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 0 ∧
      wordPrefix (columnSum p L) 4 = [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3,
       carry (columnSum p L) 4] = [0,0,0,a,1-b] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
       carry (columnSum p L) (L-4)] = [0,0,a,1-b,(a+c)%2] ∧
      (columnSum p L 3+carry (columnSum p L) (L-4))/10 = 1-b ∧
    0 < k-1 ∧ ∃ q : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 ((k-1)-1)) q K ∧ Admissible K (columnSum q K) ∧
      6 ≤ K ∧ K = L ∧ nextWidth (columnSum q K) K = L ∧
      (∀ i : Nat, i < L → nextColumns (columnSum q K) K i = columnSum p L i) ∧
      carry (columnSum q K) K = 0 ∧
      wordPrefix (columnSum q K) 4 =
        [3,10+2*a,11+5*a+2*b,6+5*b+2*c-a*(1-c)] ∧
      [carry (columnSum q K) 0,carry (columnSum q K) 1,
       carry (columnSum q K) 2,carry (columnSum q K) 3,
       carry (columnSum q K) 4] = [0,0,1,1,b] ∧
      [carry (columnSum q K) K,carry (columnSum q K) (K-1),
       carry (columnSum q K) (K-2),carry (columnSum q K) (K-3),
       carry (columnSum q K) (K-4)] = [0,1,1,b,a*(1-c)] ∧
      (columnSum q K 3+carry (columnSum q K) (K-4))/10 = b ∧
      2 ≤ k ∧ K = W ∧ Canonical (orbit 196 (k-2)) q K ∧
      ((a = 0 ∨ c = 1) →
        ThreeTenPlusGrowingHistory (k-2) K a b c q) ∧
      (a = 1 → c = 0 →
        b = 1 ∧ wordPrefix (columnSum q K) 4 = [3,12,18,10]) := by
  exact P196.Actual196NongrowthAdjacency.FourteenTwoSevenSixIncoming.actual196_fourteen_two_seven_six_two_step_history k W a b c d hW ha hb hc hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FourteenTwoSevenSixIncoming.actual196_fourteen_two_seven_six_two_step_history

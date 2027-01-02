import P196.Actual196FourFourteenFifteenNineHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourFourteenFifteenNineHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,7,7,14]) : False :=
  actual_two_seven_seven_fourteen_impossible t L d hL hd hp

example (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,15,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [4,14,15,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 4 = [2,7,7,9] :=
  actual_four_fourteen_fifteen_nine_predecessor t L d hL hd hp

#check Actual196FourFourteenFifteenNineHistory.actual_two_seven_seven_fourteen_impossible
#check Actual196FourFourteenFifteenNineHistory.actual_four_fourteen_fifteen_nine_predecessor
#print axioms Actual196FourFourteenFifteenNineHistory.actual_two_seven_seven_fourteen_impossible
#print axioms Actual196FourFourteenFifteenNineHistory.actual_four_fourteen_fifteen_nine_predecessor

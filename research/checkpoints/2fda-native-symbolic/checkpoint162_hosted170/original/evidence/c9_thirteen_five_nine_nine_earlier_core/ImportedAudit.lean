import P196.Actual196ThirteenFiveNineNineEarlierHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[13,5,9,9]) :
    0<t ∧ 5≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
      5≤K ∧ t-1<t ∧
      Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum d L) 4=[13,5,9,9] ∧
      wordPrefix (columnSum e K) 4=[6,12,14,9] ∧
      NoOverflow [13,5,9,9] (wordPrefix (columnSum e K) 4) 0 0 := by
  exact Actual196ThirteenFiveNineNineEarlierHistory.actual_thirteen_five_nine_nine_earlier_history
    t L d hL hd hp

#check Actual196ThirteenFiveNineNineEarlierHistory.actual_thirteen_five_nine_nine_earlier_history
#print axioms Actual196ThirteenFiveNineNineEarlierHistory.actual_thirteen_five_nine_nine_earlier_history

#check @Actual196ThirteenFiveNineNineEarlierHistory.actual_thirteen_five_nine_nine_earlier_history

import P196.CapActualThirteenSixNineSeventeenRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open CapActualThirteenSixNineSeventeenRestriction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,13,4,8]) : False := by
  exact CapActualThirteenSixNineSeventeenRestriction.actual_six_thirteen_four_eight_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[13,6,9,17]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 4=[6,13,9,8] := by
  exact CapActualThirteenSixNineSeventeenRestriction.actual_thirteen_six_nine_seventeen_nongrowing_predecessor t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,10,16,7]) :
    ∃ e K f H,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ 5≤H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,13,9,8] := by
  exact CapActualThirteenSixNineSeventeenRestriction.actual_four_ten_sixteen_seven_two_predecessors t L d hL hd hp

#check @CapActualThirteenSixNineSeventeenRestriction.actual_six_thirteen_four_eight_impossible
#print axioms CapActualThirteenSixNineSeventeenRestriction.actual_six_thirteen_four_eight_impossible
#check @CapActualThirteenSixNineSeventeenRestriction.actual_thirteen_six_nine_seventeen_nongrowing_predecessor
#print axioms CapActualThirteenSixNineSeventeenRestriction.actual_thirteen_six_nine_seventeen_nongrowing_predecessor
#check @CapActualThirteenSixNineSeventeenRestriction.actual_four_ten_sixteen_seven_two_predecessors
#print axioms CapActualThirteenSixNineSeventeenRestriction.actual_four_ten_sixteen_seven_two_predecessors

#check @CapActualThirteenSixNineSeventeenRestriction.actual_six_thirteen_four_eight_impossible
#check @CapActualThirteenSixNineSeventeenRestriction.actual_thirteen_six_nine_seventeen_nongrowing_predecessor
#check @CapActualThirteenSixNineSeventeenRestriction.actual_four_ten_sixteen_seven_two_predecessors

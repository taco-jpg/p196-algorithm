import P196.CapActualThreeSevenSixNineSeventeenObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualThreeSevenSixNineSeventeenObstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualThreeSevenSixNineSeventeenObstruction.actual_three_seven_six_nine_seventeen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,7,6,9,17]) : False :=
  CapActualThreeSevenSixNineSeventeenObstruction.actual_three_seven_six_nine_seventeen_impossible t L d hL hd hp
#print axioms CapActualThreeSevenSixNineSeventeenObstruction.actual_three_seven_six_nine_seventeen_impossible

#check @CapActualThreeSevenSixNineSeventeenObstruction.actual_six_fourteen_thirteen_fifth_growing_only
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 :=
  CapActualThreeSevenSixNineSeventeenObstruction.actual_six_fourteen_thirteen_fifth_growing_only t L d hL hd hp
#print axioms CapActualThreeSevenSixNineSeventeenObstruction.actual_six_fourteen_thirteen_fifth_growing_only

#check @CapActualThreeSevenSixNineSeventeenObstruction.actual_three_seven_six_nine_seventeen_impossible
#check @CapActualThreeSevenSixNineSeventeenObstruction.actual_six_fourteen_thirteen_fifth_growing_only

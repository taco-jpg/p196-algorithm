import P196.Actual196TwoSevenSevenNineGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred
set_option autoImplicit false
set_option Elab.async false
example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,7,7,9]) :
    ∃ e K z w r, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ z<2 ∧ w<2 ∧ r<2 ∧
      wordPrefix (columnSum e K) 4=[11,5+9*z,2+9*w,7+9*r] ∧
      OverflowTail [7,7,9] (segment (columnSum e K) 1 3) 11 1 1 :=
  Actual196TwoSevenSevenNineGrowingHistory.actual_two_seven_seven_nine_growing_history t L d hL hd hp
#print axioms Actual196TwoSevenSevenNineGrowingHistory.actual_two_seven_seven_nine_growing_history

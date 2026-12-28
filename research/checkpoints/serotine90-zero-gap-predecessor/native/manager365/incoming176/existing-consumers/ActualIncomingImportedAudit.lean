import P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen
open Lychrel196 DecimalDigits FoldedDecimal

example
    (n : Nat) (hn : 0<n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (step n) d L)
    (hPrefix : DecimalPrefixObstruction.Prefix (columnSum d L) L 1 7 16) :
    columnSum d L 3≤9 := by
  exact @P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen.positive_step_one_seven_sixteen_fourth_bound
    n hn d L hd hPrefix

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hPrefix : DecimalPrefixObstruction.Prefix (columnSum d L) L 1 7 16) :
    columnSum d L 3≤9 := by
  exact @P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen.actual196_one_seven_sixteen_fourth_bound
    t d L hd hPrefix

#print axioms P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen.positive_step_one_seven_sixteen_fourth_bound
#print axioms P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen.actual196_one_seven_sixteen_fourth_bound

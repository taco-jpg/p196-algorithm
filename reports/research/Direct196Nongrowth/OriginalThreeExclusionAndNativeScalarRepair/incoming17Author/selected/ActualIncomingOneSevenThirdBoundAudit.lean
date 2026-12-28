import P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound
open Lychrel196 DecimalDigits FoldedDecimal

example
    (n : Nat) (hn : 0<n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (step n) d L)
    (hPrefix : 3≤L ∧ columnSum d L 0=1 ∧ columnSum d L 1=7) :
    columnSum d L 2≤16 := by
  exact @P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound.positive_step_one_seven_third_bound
    n hn d L hd hPrefix

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hPrefix : 3≤L ∧ columnSum d L 0=1 ∧ columnSum d L 1=7) :
    columnSum d L 2≤16 := by
  exact @P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound.actual196_one_seven_third_bound
    t d L hd hPrefix

#print axioms P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound.positive_step_one_seven_third_bound

#print axioms P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound.actual196_one_seven_third_bound

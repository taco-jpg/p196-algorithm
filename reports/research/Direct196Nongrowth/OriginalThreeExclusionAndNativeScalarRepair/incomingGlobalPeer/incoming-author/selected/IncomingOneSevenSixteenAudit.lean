import P196.Direct196Nongrowth.IncomingOneSevenSixteen
open Lychrel196 DecimalDigits FoldedDecimal

example
    (p : Nat → Nat) (N : Nat) (hp : Admissible N p) (hN : 4≤N)
    (hPrefix : nextColumns p N 0=1 ∧ nextColumns p N 1=7 ∧
      nextColumns p N 2=16) :
    nextColumns p N 3≤9 := by
  exact @P196.Direct196Nongrowth.IncomingOneSevenSixteen.incoming_one_seven_sixteen_fourth_bound
    p N hp hN hPrefix

#print axioms P196.Direct196Nongrowth.IncomingOneSevenSixteen.incoming_one_seven_sixteen_fourth_bound

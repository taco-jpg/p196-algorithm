import P196.Direct196Nongrowth.IncomingOneSevenThirdBound
open Lychrel196 DecimalDigits FoldedDecimal

example
    (p : Nat → Nat) (N : Nat) (hp : Admissible N p) (hN : 2≤N)
    (hPrefix : nextColumns p N 0=1 ∧ nextColumns p N 1=7) :
    nextColumns p N 2≤16 := by
  exact @P196.Direct196Nongrowth.IncomingOneSevenThirdBound.incoming_one_seven_third_bound
    p N hp hN hPrefix

#print axioms P196.Direct196Nongrowth.IncomingOneSevenThirdBound.incoming_one_seven_third_bound

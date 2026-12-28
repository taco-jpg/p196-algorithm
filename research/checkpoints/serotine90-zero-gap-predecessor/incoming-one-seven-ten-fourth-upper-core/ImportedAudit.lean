import P196.Direct196Nongrowth.IncomingOneSevenTenFourthUpper
open Lychrel196 DecimalDigits FoldedDecimal

example (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 4≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=7)
    (h2 : nextColumns a N 2=10) :
    nextColumns a N 3≤14 :=
  P196.Direct196Nongrowth.IncomingOneSevenTenFourthUpper.incoming_one_seven_ten_fourth_upper
    a N ha hN h0 h1 h2

#print axioms P196.Direct196Nongrowth.IncomingOneSevenTenFourthUpper.incoming_one_seven_ten_fourth_upper

import P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

/-! Complete unspecialized full8 application, including all eight
source/carry/output conjuncts. SOURCE_ONLY_UNCOMPILED. -/
example
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 5≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=7)
    (h2 : nextColumns a N 2=10)
    (h3 : nextColumns a N 3=14) :
    a 2=4 ∧ a 3=9 ∧
    carry a 3=0 ∧ carry a 4=0 ∧
    backCarry a N 2=0 ∧ backCarry a N 3=1 ∧ backCarry a N 4=1 ∧
    nextColumns a N 4≤9 :=
  P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper.incoming_one_seven_ten_fourteen_fifth_upper
    a N ha hN h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper.incoming_one_seven_ten_fourteen_fifth_upper

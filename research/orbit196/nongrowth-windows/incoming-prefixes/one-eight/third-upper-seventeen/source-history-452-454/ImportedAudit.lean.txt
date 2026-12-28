import P196.Direct196Nongrowth.IncomingOneEightThirdUpper

/-! Complete six-input imported application. SOURCE_ONLY_UNCOMPILED. -/
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.IncomingOneEightThirdUpper
set_option autoImplicit false
set_option Elab.async false

example
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 3≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=8) :
    nextColumns a N 2≤17 :=
  incoming_one_eight_third_upper a N ha hN h0 h1

#print axioms P196.Direct196Nongrowth.IncomingOneEightThirdUpper.incoming_one_eight_third_upper

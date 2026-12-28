import P196.Direct196Nongrowth.IncomingOneNineSevenFourthLower
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
namespace P196.Direct196Nongrowth.IncomingOneNineSevenFourthLowerAudit
example (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 4≤N)
    (h0 : nextColumns a N 0=1) (h1 : nextColumns a N 1=9)
    (h2 : nextColumns a N 2=7) :
    9≤nextColumns a N 3 :=
  P196.Direct196Nongrowth.IncomingOneNineSevenFourthLower.incoming_one_nine_seven_fourth_lower a N ha hN h0 h1 h2
#check @P196.Direct196Nongrowth.IncomingOneNineSevenFourthLower.incoming_one_nine_seven_fourth_lower
#print axioms P196.Direct196Nongrowth.IncomingOneNineSevenFourthLower.incoming_one_nine_seven_fourth_lower
end P196.Direct196Nongrowth.IncomingOneNineSevenFourthLowerAudit

import P196.Direct196Nongrowth.TerminalTenNineNineOutputNineScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
set_option autoImplicit false
set_option Elab.async false
example
    (x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hLow : (terminalFourthValues 9 x y z).1 ≤ 9) :
    (x = 0 ∧ y = 1 ∧ z = 1 ∧ terminalFourthValues 9 x y z = (9, 9)) ∨
    (x = 1 ∧ terminalFourthValues 9 x y z = (0, 2 * y + z) ∧
      2 * y + z ≤ 3) := by
  exact P196.Direct196Nongrowth.TerminalTenNineNineOutputNineScalar.terminal_output_nine_coordinates x y z hx hy hz hLow
#print axioms P196.Direct196Nongrowth.TerminalTenNineNineOutputNineScalar.terminal_output_nine_coordinates

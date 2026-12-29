import P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Exact terminal coordinates when the existing fourth input is9.
The original scalar terminal map is reused without enumerating its full domain.
No physical realization or actual196 membership is assumed here. -/
namespace P196.Direct196Nongrowth.TerminalTenNineNineOutputNineScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

private theorem one_bit_output (y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1) :
    terminalFourthValues 9 1 y z = (0, 2 * y + z) := by
  have hyQ : y / 10 = 0 := by omega
  have hyzQ : (y + z) / 10 = 0 := by omega
  simp [terminalFourthValues, hyQ, hyzQ]

theorem terminal_output_nine_coordinates
    (x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hLow : (terminalFourthValues 9 x y z).1 ≤ 9) :
    (x = 0 ∧ y = 1 ∧ z = 1 ∧ terminalFourthValues 9 x y z = (9, 9)) ∨
    (x = 1 ∧ terminalFourthValues 9 x y z = (0, 2 * y + z) ∧
      2 * y + z ≤ 3) := by
  by_cases hx0 : x = 0
  · subst x
    by_cases hy0 : y = 0
    · subst y
      have hzQ : (18 + z) / 10 = 1 := by omega
      have hBad : 17 ≤ 9 := by
        simpa [terminalFourthValues, hzQ] using hLow
      omega
    · have hy1 : y = 1 := by omega
      subst y
      by_cases hz0 : z = 0
      · subst z
        have hBad : 18 ≤ 9 := by
          simpa [terminalFourthValues] using hLow
        omega
      · have hz1 : z = 1 := by omega
        subst z
        exact Or.inl ⟨rfl, rfl, rfl, by decide⟩
  · have hx1 : x = 1 := by omega
    subst x
    exact Or.inr ⟨rfl, one_bit_output y z hy hz, by omega⟩

#print axioms terminal_output_nine_coordinates
end P196.Direct196Nongrowth.TerminalTenNineNineOutputNineScalar

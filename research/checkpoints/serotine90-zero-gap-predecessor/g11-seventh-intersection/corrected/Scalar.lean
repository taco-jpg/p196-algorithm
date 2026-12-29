import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

/-! SOURCE_ONLY_UNCOMPILED.
New SAME-column arithmetic intersection for the retained G5=7/16
histories. All three incoming bits and all four coefficients remain
matched. The physical and original23 attachments are separate work. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatScalar

open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def SevenSeventhFlatRows (a b c d x y z : Nat) : Prop :=
    (a = 5 ∧ b = 11 ∧ c = 3 ∧ d = 7 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 5 ∧ b = 11 ∧ c = 4 ∧ d = 8 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
    (a = 5 ∧ b = 11 ∧ c = 4 ∧ d = 9 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
    (a = 6 ∧ b = 12 ∧ c = 5 ∧ d = 11 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 6 ∧ b = 13 ∧ c = 8 ∧ d = 16 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
    (a = 6 ∧ b = 13 ∧ c = 8 ∧ d = 17 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
    (a = 7 ∧ b = 14 ∧ c = 9 ∧ d = 18 ∧ x = 0 ∧ y = 0 ∧ z = 0)

def SixteenSeventhFlatRows (a b c d x y z : Nat) : Prop :=
    (a = 7 ∧ b = 15 ∧ c = 11 ∧ d = 2 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
    (a = 8 ∧ b = 16 ∧ c = 13 ∧ d = 7 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 8 ∧ b = 16 ∧ c = 14 ∧ d = 8 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
    (a = 8 ∧ b = 17 ∧ c = 15 ∧ d = 11 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 9 ∧ b = 18 ∧ c = 18 ∧ d = 16 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
    (a = 9 ∧ b = 18 ∧ c = 18 ∧ d = 17 ∧ x = 0 ∧ y = 1 ∧ z = 1)

private theorem seven_linear_rows
    (a b c d x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : a = 5 ∨ a = 6 ∨ a = 7)
    (hd : d = 2 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨
      d = 16 ∨ d = 17 ∨ d = 18)
    (hAB : b = 2 * a + x)
    (hBC : c + 20 = 2 * b + 1 + y)
    (hCD : d = 2 * c + z)
    (hNotTwo : d ≠ 2) :
    SevenSeventhFlatRows a b c d x y z := by
  unfold SevenSeventhFlatRows
  rcases ha with rfl | rfl | rfl <;>
    rcases bit_cases x hx with rfl | rfl <;>
    rcases bit_cases y hy with rfl | rfl <;>
    rcases bit_cases z hz with rfl | rfl <;> omega

private theorem sixteen_linear_rows
    (a b c d x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hb : b ≤ 18)
    (ha : a = 7 ∨ a = 8 ∨ a = 9)
    (hd : d = 2 ∨ d = 7 ∨ d = 8 ∨ d = 11 ∨
      d = 16 ∨ d = 17 ∨ d = 18)
    (hAB : b = 2 * a + x)
    (hBC : c + 20 = 2 * b + 1 + y)
    (hCD : d + 20 = 2 * c + z) :
    SixteenSeventhFlatRows a b c d x y z := by
  unfold SixteenSeventhFlatRows
  rcases ha with rfl | rfl | rfl <;>
    rcases bit_cases x hx with rfl | rfl <;>
    rcases bit_cases y hy with rfl | rfl <;>
    rcases bit_cases z hz with rfl | rfl <;> omega

private theorem sixteen_rows_not_eighteen (a b c d x y z : Nat)
    (h : SixteenSeventhFlatRows a b c d x y z) : d ≠ 18 := by
  rcases h with h | h | h | h | h | h <;> omega

theorem seven_seventh_flat_intersection
    (a b c d x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : a = 5 ∨ a = 6 ∨ a = 7)
    (hd : d = 2 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨
      d = 16 ∨ d = 17 ∨ d = 18)
    (hAB : b = 2 * a + x)
    (hBC : c + 20 = 2 * b + 1 + y)
    (hCD : d = 2 * c + z)
    (hNotTwo : d ≠ 2) :
    SevenSeventhFlatRows a b c d x y z := by
  exact seven_linear_rows a b c d x y z hx hy hz ha hd hAB hBC hCD hNotTwo

theorem sixteen_seventh_flat_intersection
    (a b c d x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hb : b ≤ 18)
    (ha : a = 7 ∨ a = 8 ∨ a = 9)
    (hd : d = 2 ∨ d = 7 ∨ d = 8 ∨ d = 11 ∨
      d = 16 ∨ d = 17 ∨ d = 18)
    (hAB : b = 2 * a + x)
    (hBC : c + 20 = 2 * b + 1 + y)
    (hCD : d + 20 = 2 * c + z) :
    SixteenSeventhFlatRows a b c d x y z ∧ d ≠ 18 := by
  have h := sixteen_linear_rows a b c d x y z hx hy hz hb ha hd hAB hBC hCD
  exact ⟨h, sixteen_rows_not_eighteen a b c d x y z h⟩

#print axioms seven_seventh_flat_intersection
#print axioms sixteen_seventh_flat_intersection
end P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatScalar

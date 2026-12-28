import P196.Foundations.LychrelDigitSums
namespace P196.Research.RefinedForwardBoundIsolated
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem carry_bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  omega

private theorem bounded_eighteen_cases (a : Nat) (ha : a ≤ 18) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by
  omega

theorem refined_forward_bound_scalar
    (u a21 a22 p21 p22 x ah ph : Nat)
    (ha22 : a22 ≤ 18) (hah : ah ≤ 1) (hph : ph ≤ 1)
    (ha21 : a21 + 2 = u) (hp21 : p21 = u + 8)
    (hp22 : p22 = a22 % 10 + (a21 + (a22 + ah) / 10) % 10)
    (hx : x = (p22 + 1) % 10 + (p21 + (p22 + ph) / 10) % 10) :
    (u = 7 → 5 ≤ x ∧ x ≤ 14) ∧
      (u = 8 → 6 ≤ x ∧ x ≤ 15) := by
  refine ⟨?_, ?_⟩
  · intro hu
    have baseEq : a21 = 5 := Nat.add_right_cancel (show a21 + 2 = 5 + 2 from ha21.trans hu)
    have priorEq : p21 = 15 := by simpa only [hu, Nat.reduceAdd] using hp21
    rcases bounded_eighteen_cases a22 ha22 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases ah hah with rfl | rfl <;>
      rcases carry_bit_cases ph hph with rfl | rfl <;>
      subst a21 p21 p22 x u <;> decide
  · intro hu
    have baseEq : a21 = 6 := Nat.add_right_cancel (show a21 + 2 = 6 + 2 from ha21.trans hu)
    have priorEq : p21 = 16 := by simpa only [hu, Nat.reduceAdd] using hp21
    rcases bounded_eighteen_cases a22 ha22 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases ah hah with rfl | rfl <;>
      rcases carry_bit_cases ph hph with rfl | rfl <;>
      subst a21 p21 p22 x u <;> decide


#print axioms refined_forward_bound_scalar
end P196.Research.RefinedForwardBoundIsolated

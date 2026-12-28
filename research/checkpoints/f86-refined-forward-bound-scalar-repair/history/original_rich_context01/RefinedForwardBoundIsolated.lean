import P196.Foundations.LychrelDigitSums
namespace P196.Research.RefinedForwardBoundIsolated
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem refined_forward_bound_scalar
    (u a21 a22 p21 p22 x ah ph : Nat)
    (ha22 : a22 ≤ 18) (hah : ah ≤ 1) (hph : ph ≤ 1)
    (ha21 : a21 + 2 = u) (hp21 : p21 = u + 8)
    (hp22 : p22 = a22 % 10 + (a21 + (a22 + ah) / 10) % 10)
    (hx : x = (p22 + 1) % 10 + (p21 + (p22 + ph) / 10) % 10) :
    (u = 7 → 5 ≤ x ∧ x ≤ 14) ∧
      (u = 8 → 6 ≤ x ∧ x ≤ 15) := by
  refine ⟨?_, ?_⟩
  all_goals intro hu
  all_goals have hAA : a22 = 0 ∨ a22 = 1 ∨ a22 = 2 ∨ a22 = 3 ∨
    a22 = 4 ∨ a22 = 5 ∨ a22 = 6 ∨ a22 = 7 ∨ a22 = 8 ∨ a22 = 9 ∨
    a22 = 10 ∨ a22 = 11 ∨ a22 = 12 ∨ a22 = 13 ∨ a22 = 14 ∨
    a22 = 15 ∨ a22 = 16 ∨ a22 = 17 ∨ a22 = 18 := by omega
  all_goals have hAH : ah = 0 ∨ ah = 1 := by omega
  all_goals have hPH : ph = 0 ∨ ph = 1 := by omega
  all_goals rcases hAA with hAA | hAA | hAA | hAA | hAA | hAA | hAA | hAA |
    hAA | hAA | hAA | hAA | hAA | hAA | hAA | hAA | hAA | hAA | hAA
  all_goals rcases hAH with hAH | hAH
  all_goals rcases hPH with hPH | hPH
  all_goals subst a22 ah ph
  all_goals omega


#print axioms refined_forward_bound_scalar
end P196.Research.RefinedForwardBoundIsolated

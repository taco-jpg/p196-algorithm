import Std

/-! Exact fourth-cell carry narrowing for the original D7 continuation.
The two suffix carries u and z remain independent. This scalar theorem
uses only the displayed natural-number equations and binary bounds;
it asserts no original-orbit or global row conclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.B581U9SevenFourthCellCarryScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fourth_cell_positive_reverse_cases
    (sigma c e u z r b nu g : Nat)
    (hSigma : sigma≤1) (hC : c≤1) (hE : e≤1)
    (hU : u≤1) (hZ : z≤1)
    (hR : r=1+2*sigma+c)
    (hB : b=2*r+e)
    (hNu : nu=(b+u)/10)
    (hG : g=(b+1)%10+2+nu)
    (hTarget : (g+z)/10=1) :
    sigma=1 ∧ nu=0 ∧
      ((c=0 ∧ e=0 ∧ g=9 ∧ z=1) ∨
       (c=0 ∧ e=1 ∧ g=10) ∨
       (c=1 ∧ e=0 ∧ g=11)) := by
  have hSigmaCases : sigma=0 ∨ sigma=1 := by omega
  have hCCases : c=0 ∨ c=1 := by omega
  have hECases : e=0 ∨ e=1 := by omega
  have hUCases : u=0 ∨ u=1 := by omega
  have hZCases : z=0 ∨ z=1 := by omega
  rcases hSigmaCases with rfl | rfl
  all_goals rcases hCCases with rfl | rfl
  all_goals rcases hECases with rfl | rfl
  all_goals rcases hUCases with rfl | rfl
  all_goals rcases hZCases with rfl | rfl
  all_goals subst r
  all_goals subst b
  all_goals subst nu
  all_goals subst g
  all_goals
    simp_all [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod]

#print axioms fourth_cell_positive_reverse_cases
end UniformCapLeftTailDynamics.B581U9SevenFourthCellCarryScalar

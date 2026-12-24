import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem certificate_13_0 : Certificate 13 0 := by
  unfold Certificate
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro j
    rcases j with ⟨j,hj⟩
    change j<7 at hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    all_goals
      subst j
      rfl
  · rfl

private theorem certificate_13_1 : Certificate 13 1 := by
  unfold Certificate
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro j
    rcases j with ⟨j,hj⟩
    change j<7 at hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    all_goals
      subst j
      rfl
  · rfl

private theorem certificate_13_2 : Certificate 13 2 := by
  unfold Certificate
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro j
    rcases j with ⟨j,hj⟩
    change j<7 at hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hc with h|h|h|h|h|h|h
    all_goals
      subst j
      rfl
  · rfl

theorem certificate_13 : ∀ b : Fin 3, Certificate 13 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_13_0
  · subst b; exact certificate_13_1
  · subst b; exact certificate_13_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_13

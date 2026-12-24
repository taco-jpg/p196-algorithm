import P196.ResidualCylinder10.KernelDefs

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem certificate_17_0 : Certificate 17 0 := by
  unfold Certificate
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro j
    rcases j with ⟨j,hj⟩
    change j<14 at hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals
      subst j
      rfl
  · rfl

private theorem certificate_17_1 : Certificate 17 1 := by
  unfold Certificate
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro j
    rcases j with ⟨j,hj⟩
    change j<14 at hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals
      subst j
      rfl
  · rfl

private theorem certificate_17_2 : Certificate 17 2 := by
  unfold Certificate
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro j
    rcases j with ⟨j,hj⟩
    change j<14 at hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    all_goals
      subst j
      rfl
  · rfl

theorem certificate_17 : ∀ b : Fin 3, Certificate 17 b.val := by
  intro b
  rcases b with ⟨b,hb⟩
  have hc : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hc with h|h|h
  · subst b; exact certificate_17_0
  · subst b; exact certificate_17_1
  · subst b; exact certificate_17_2

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificate_17

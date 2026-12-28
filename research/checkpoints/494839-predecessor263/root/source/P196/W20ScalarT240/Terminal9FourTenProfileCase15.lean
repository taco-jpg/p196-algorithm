import P196.W20ScalarT240.Terminal9FourTenProfileDefinitions

namespace W20ScalarT240.Terminal9FourTenProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem at_15 : ∀ a b c d e f g h i : Fin 2, TenGate 15 a b c d e f g h i := by
  intro a
  have hbound : a.val<2 := a.isLt
  have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
    by_cases hz : a.val=0
    · exact Or.inl (Fin.ext hz)
    · exact Or.inr (Fin.ext (by omega))
  rcases ha with ha | ha
  · subst a
    decide +kernel
  · subst a
    intro b c d e f g h i _ _ _ _
    change TenResult 15 1
    unfold TenResult
    decide

#print axioms at_15
end W20ScalarT240.Terminal9FourTenProfile

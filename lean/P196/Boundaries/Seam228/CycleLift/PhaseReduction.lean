import P196.Boundaries.Seam76.CycleLift.VariableAcceptance

/-! A shared phase interface for the original456-step fixture. Source and
target words are unchanged during transport; no seam period is assumed. -/
namespace N76Fixture

open MovingWall N76CycleLift

set_option Elab.async false

theorem localEdge_mod76 (Q Z : List Nat) (hQ : ∀ v ∈ Q, v ≤ 18) :
    ∀ t, t < 456 →
      (mwedgeOK 10 (localEdge t Q Z) = true ↔
        mwedgeOK 10 (localEdge (t % 76) Q Z) = true) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases hs : t < 76
    · simp only [Nat.mod_eq_of_lt hs]
    · have hp : t - 76 < t := by omega
      have he : t - 76 + 76 = t := by omega
      have hm : (t - 76) % 76 = t % 76 := by omega
      have hshift := localEdge_shift76_variable (t - 76) (by omega) Q Z hQ
      rw [he] at hshift
      exact hshift.trans (by simpa only [hm] using ih (t - 76) hp (by omega))

#print axioms localEdge_mod76
end N76Fixture

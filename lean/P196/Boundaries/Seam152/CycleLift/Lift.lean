import P196.Boundaries.Seam152.CycleLift.Target
import P196.Boundaries.Seam76.CycleLift.VariableAcceptance

/-! Exact two-lap acceptance lift. The seam index remains modulo152 throughout.
The imported transport theorem handles the original normalization, padding,
rotations and moving trims. No equality between Q76 and Q0 is assumed. -/
namespace N152Audit

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

theorem localEdge_shift152 (t : Nat) (ht : t < 304) (Q Z : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    mwedgeOK 10 (localEdge (t + 152) Q Z) = true ↔
      mwedgeOK 10 (localEdge t Q Z) = true := by
  have h1 := localEdge_shift76_variable (t + 76) (by omega) Q Z hQ
  have h0 := localEdge_shift76_variable t (by omega) Q Z hQ
  have he : t + 76 + 76 = t + 152 := by omega
  simpa only [he] using h1.trans h0

theorem edge152_shift152 (Q : Nat → List Nat) (t : Nat) (ht : t < 304)
    (hQ : ∀ v ∈ Q (t % 152), v ≤ 18) :
    mwedgeOK 10 (edge152 Q (t + 152)) = true ↔
      mwedgeOK 10 (edge152 Q t) = true := by
  have h0 : (t + 152) % 152 = t % 152 := by omega
  have h1 : (t + 152 + 1) % 152 = (t + 1) % 152 := by omega
  simpa only [edge152, localEdge, h0, h1] using
    localEdge_shift152 t ht (Q (t % 152)) (Q ((t + 1) % 152)) hQ

theorem first152_seams_bounded (Q : Nat → List Nat)
    (h : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    ∀ t, t < 152 → ∀ v ∈ Q t, v ≤ 18 := by
  intro t ht v hv
  have hb := (mwedgeOK_sound (h t ht)).1.boundJ
  apply hb v
  change v ∈ junction (pieces t) (Q (t % 152))
  rw [Nat.mod_eq_of_lt ht]
  simp only [junction, List.mem_append]
  exact Or.inl (Or.inr hv)

/-- Actual first152 edge acceptance implies all456 absolute-phase checks.
There is no prescribed width or independent carry premise. -/
theorem all456_from_first152 (Q : Nat → List Nat)
    (h : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    ∀ t, t < 456 → mwedgeOK 10 (edge152 Q t) = true := by
  have bounded := first152_seams_bounded Q h
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases hsmall : t < 152
    · exact h t hsmall
    · have hp : t - 152 < t := by omega
      have hs : t - 152 < 304 := by omega
      have hprev := ih (t - 152) hp (by omega)
      have hshift := edge152_shift152 Q (t - 152) hs
        (bounded ((t - 152) % 152) (Nat.mod_lt _ (by decide)))
      have he : t - 152 + 152 = t := by omega
      simpa only [he] using hshift.mpr hprev

theorem first152_iff_target (Q : Nat → List Nat) : First152 Q ↔ Target Q := by
  constructor
  · rintro ⟨hw, he⟩
    exact ⟨hw, all456_from_first152 Q he⟩
  · rintro ⟨hw, he⟩
    exact ⟨hw, fun t ht => he t (by omega)⟩

#print axioms localEdge_shift152
#print axioms edge152_shift152
#print axioms first152_seams_bounded
#print axioms all456_from_first152
#print axioms first152_iff_target

end N152Audit

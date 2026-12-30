import P196.Boundaries.Seam228.CycleLift.PhaseReduction

/-! The original rec0/U20/V3 fixture with three independent seam laps.
Absolute pieces and trims are unchanged; only the seam index is modulo228. -/
namespace N228Construction

open MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

def edge228 (Q : Nat → List Nat) (t : Nat) : MWEdge :=
  localEdge t (Q (t % 228)) (Q ((t + 1) % 228))

def First228 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 228 → mwedgeOK 10 (edge228 Q t) = true

def Target (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 456 → mwedgeOK 10 (edge228 Q t) = true

theorem displacement_rate (t : Nat) : t * 30 / 228 = displacement t := by
  unfold displacement
  omega

theorem three_lap_targets (Q : Nat → List Nat) :
    (edge228 Q 75).J2 = junction (pieces 76) (Q 76) ∧
    (edge228 Q 151).J2 = junction (pieces 152) (Q 152) ∧
    (edge228 Q 227).J2 = junction (pieces 228) (Q 0) ∧
    (edge228 Q 455).J2 = junction (pieces 456) (Q 0) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem first228_seams_bounded (Q : Nat → List Nat) (hE : First228 Q) :
    ∀ t, t < 228 → ∀ v ∈ Q t, v ≤ 18 := by
  intro t ht v hv
  have hb := (mwedgeOK_sound (hE t ht)).1.boundJ
  apply hb v
  change v ∈ junction (pieces t) (Q (t % 228))
  rw [Nat.mod_eq_of_lt ht]
  simp only [junction, List.mem_append]
  exact Or.inl (Or.inr hv)

/-- Reduce absolute phases using the shared original76-phase equivalence,
while retaining modulo228 source and target words. -/
theorem all456_from_first228 (Q : Nat → List Nat) (hE : First228 Q) : Target Q := by
  intro t ht
  let u := t % 228
  have hu : u < 228 := Nat.mod_lt _ (by decide)
  have hQ := first228_seams_bounded Q hE u hu
  have he : mwedgeOK 10
      (localEdge u (Q u) (Q ((u + 1) % 228))) = true := by
    simpa only [edge228, Nat.mod_eq_of_lt hu] using hE u hu
  have hc := (N76Fixture.localEdge_mod76 _ _ hQ u (by omega)).mp he
  have hm : u % 76 = t % 76 := by dsimp [u]; omega
  have hn : (u + 1) % 228 = (t + 1) % 228 := by dsimp [u]; omega
  rw [hm] at hc
  have ha := (N76Fixture.localEdge_mod76 _ _ hQ t ht).mpr hc
  simpa only [edge228, u, hn] using ha

theorem first228_iff_target (Q : Nat → List Nat) : First228 Q ↔ Target Q := by
  constructor
  · exact all456_from_first228 Q
  · intro h t ht
    exact h t (by omega)

#print axioms displacement_rate
#print axioms three_lap_targets
#print axioms first228_seams_bounded
#print axioms all456_from_first228
#print axioms first228_iff_target
end N228Construction

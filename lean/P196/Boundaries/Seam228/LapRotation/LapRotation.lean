import P196.Boundaries.Seam228.CycleLift.PhaseRows

/-! Canonical root-mass representative within the class2 mod3 N228 branch.
The rotation moves whole76-phase laps and uses the original physical checks.
It does not identify the resulting seed with an orbit point of the old seed. -/
namespace N228Construction.Rotation

open MovingWall N76CycleLift

set_option Elab.async false

def rotateLaps (Q : Nat → List Nat) (j : Fin 3) (t : Nat) : List Nat :=
  Q ((t + 76 * j.val) % 228)

/-- Actual acceptance is preserved by a whole-lap rotation. The absolute
pieces remain those of phase t; the existing76 transport supplies the bridge. -/
theorem rotated_first228 (Q : Nat → List Nat) (hE : First228 Q) (j : Fin 3) :
    First228 (rotateLaps Q j) := by
  intro t ht
  let u := t + 76 * j.val
  have hj := j.isLt
  have hu : u < 456 := by dsimp [u]; omega
  have hq := first228_seams_bounded Q hE (u % 228) (Nat.mod_lt _ (by decide))
  have he := all456_from_first228 Q hE u hu
  change mwedgeOK 10 (localEdge u (Q (u % 228)) (Q ((u + 1) % 228))) = true at he
  have hc := (N76Fixture.localEdge_mod76 _ _ hq u hu).mp he
  have hm : u % 76 = t % 76 := by dsimp [u]; omega
  rw [hm] at hc
  have hr := (N76Fixture.localEdge_mod76 _ _ hq t (by omega)).mpr hc
  have ht0 : t % 228 = t := Nat.mod_eq_of_lt ht
  have ht1 : ((t + 1) % 228 + 76 * j.val) % 228 = (u + 1) % 228 := by
    dsimp [u]
    omega
  change mwedgeOK 10 (localEdge t
    (Q ((t % 228 + 76 * j.val) % 228))
    (Q (((t + 1) % 228 + 76 * j.val) % 228))) = true
  rw [ht0, ht1]
  exact hr

theorem rotated_width18 (Q : Nat → List Nat) (hW : Width18 Q) (j : Fin 3) :
    Width18 (rotateLaps Q j) := by
  intro t _
  exact hW _ (Nat.mod_lt _ (by decide))

private theorem root_mass_normal_form (Q : Nat → List Nat) (hE : First228 Q)
    (h0 : (Q 0).sum % 3 = 2) :
    ∃ j : Fin 3, (rotateLaps Q j 0).sum % 9 = 2 := by
  have hr := first228_root_relations Q hE
  have hc : (Q 0).sum % 9 = 2 ∨ (Q 0).sum % 9 = 5 ∨ (Q 0).sum % 9 = 8 := by omega
  rcases hc with hc | hc | hc
  · refine ⟨⟨0, by decide⟩, ?_⟩
    change (Q 0).sum % 9 = 2
    exact hc
  · refine ⟨⟨2, by decide⟩, ?_⟩
    change (Q 152).sum % 9 = 2
    omega
  · refine ⟨⟨1, by decide⟩, ?_⟩
    change (Q 76).sum % 9 = 2
    omega

/-- The selected mass2 mod9 branch represents every accepted width18 seam
whose original root mass is2 mod3, via a genuine accepted lap rotation. -/
theorem class2_mass2_representative (Q : Nat → List Nat)
    (hE : First228 Q) (hW : Width18 Q) (h0 : (Q 0).sum % 3 = 2) :
    ∃ j : Fin 3, First228 (rotateLaps Q j) ∧ Width18 (rotateLaps Q j) ∧
      (rotateLaps Q j 0).sum % 9 = 2 := by
  obtain ⟨j, hj⟩ := root_mass_normal_form Q hE h0
  exact ⟨j, rotated_first228 Q hE j, rotated_width18 Q hW j, hj⟩

theorem class2_existence_iff_mass2 :
    (∃ Q : Nat → List Nat, First228 Q ∧ Width18 Q ∧ (Q 0).sum % 3 = 2) ↔
    (∃ Q : Nat → List Nat, First228 Q ∧ Width18 Q ∧ (Q 0).sum % 9 = 2) := by
  constructor
  · rintro ⟨Q, hE, hW, h0⟩
    obtain ⟨j, hj⟩ := class2_mass2_representative Q hE hW h0
    exact ⟨rotateLaps Q j, hj⟩
  · rintro ⟨Q, hE, hW, h0⟩
    exact ⟨Q, hE, hW, by omega⟩

#print axioms rotated_first228
#print axioms rotated_width18
#print axioms class2_mass2_representative
#print axioms class2_existence_iff_mass2
end N228Construction.Rotation

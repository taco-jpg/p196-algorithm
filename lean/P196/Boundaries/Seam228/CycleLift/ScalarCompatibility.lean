import P196.Boundaries.Seam152.LapCharge.LapCharge

/-! Three laps of the existing76-frame scalar mass recurrence. Its established
one-lap map is reused; no physical seam or normalization witness is supplied. -/
namespace N228Construction

open N152LapCharge

set_option Elab.async false

theorem offset_add76 (t : Nat) : offset (t + 76) = offset t := by
  unfold offset
  have h : (t + 76) % 76 = t % 76 := by omega
  rw [h]

theorem advance_residue (n : Nat) (s : Int) : advance n s % 9 = advance n s := by
  cases n <;> simp only [advance, Int.emod_emod]

theorem advance_shift76 (s : Int) :
    ∀ n, advance (76 + n) s = advance n (advance 76 s) := by
  intro n
  induction n with
  | zero =>
    change advance 76 s = advance 76 s % 9
    exact (advance_residue 76 s).symm
  | succ n ih =>
    change (2 * advance (76 + n) s + offset (76 + n)) % 9 =
      (2 * advance n (advance 76 s) + offset n) % 9
    rw [ih, Nat.add_comm 76 n, offset_add76]

/-- The third lap returns every residue, including nonzero-mod3 roots. -/
theorem three_lap_formula (s : Int) : advance 228 s = s % 9 := by
  have h1 := advance_shift76 s 152
  have h2 := advance_shift76 (advance 76 s) 76
  change advance 228 s = advance 152 (advance 76 s) at h1
  change advance 152 (advance 76 s) = advance 76 (advance 76 (advance 76 s)) at h2
  rw [h1, h2, lap_formula, lap_formula, lap_formula]
  omega

theorem every_root_scalar_compatible (s : Int) :
    ∃ S : Nat → Int, S 0 = s % 9 ∧ S 228 = S 0 ∧
      ∀ t, t < 228 → S (t + 1) % 9 = (2 * S t + offset t) % 9 := by
  refine ⟨fun n => advance n s, rfl, three_lap_formula s, ?_⟩
  intro t _
  rw [advance_residue]
  rfl

/-- Concrete scalar root residues2→5→8→2; none is divisible by3. This is a
compatibility calculation for the recurrence, not a seam-table candidate. -/
theorem mass2_scalar_lap_roots :
    advance 0 2 = 2 ∧ advance 76 2 = 5 ∧
    advance 152 2 = 8 ∧ advance 228 2 = 2 := by
  have h1 := lap_formula 2
  have h2 := advance_shift76 2 76
  have h3 := lap_formula (advance 76 2)
  have h4 := three_lap_formula 2
  change advance 152 2 = advance 76 (advance 76 2) at h2
  exact ⟨rfl, by omega, by omega, by omega⟩

#print axioms offset_add76
#print axioms advance_residue
#print axioms advance_shift76
#print axioms three_lap_formula
#print axioms every_root_scalar_compatible
#print axioms mass2_scalar_lap_roots
end N228Construction

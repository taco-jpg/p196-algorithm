import P196.Boundaries.Seam152.LapCharge.PhysicalLaps
import P196.Boundaries.Seam152.LapCharge.Export

/-! Original-checker specialization of the previously proved residue table
and bounded quotient exports. No solver model is modified by this module. -/
namespace N152LapCharge.Physical

open MovingWall N152Audit

set_option Elab.async false

theorem first152_phase_residues (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Fin 76) :
    ((Q t.val).sum : Int) % 9 = ((Q (t.val + 76)).sum : Int) % 9 ∧
    ((Q t.val).sum : Int) % 3 = residues3.getD t.val 0 ∧
    ((Q (t.val + 76)).sum : Int) % 3 = residues3.getD t.val 0 := by
  have ht := t.isLt
  have h0 : t.val < 152 := by omega
  have h1 : t.val + 76 < 152 := by omega
  have h := first152_mass_phases Q hE t.val (by omega)
  simp only [mass, Nat.mod_eq_of_lt h0, Nat.add_comm 76 t.val,
    Nat.mod_eq_of_lt h1] at h
  have hr := residue_table t
  exact ⟨h.1, by omega, by omega⟩

/-- All152 actual phase rows, with the inherited width18 quotient bound. -/
theorem first152_mod3_rows (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Fin 76) (j : Fin 2) :
    ∃ q : Int, 0 ≤ q ∧ q ≤ 108 ∧
      ((Q (t.val + 76 * j.val)).sum : Int) - 3 * q = residues3.getD t.val 0 := by
  have ht := t.isLt
  have hj := j.isLt
  have hp : t.val + 76 * j.val < 152 := by omega
  have hs := first152_phase_residues Q hE t
  apply width18_mod3_row (Q (t.val + 76 * j.val)) t (hQ _ hp)
    (first152_seams_bounded Q hE _ hp)
  rw [residue_table]
  have hj01 : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj01 with hj0 | hj1
  · simpa only [hj0, Nat.mul_zero, Nat.add_zero] using hs.2.1
  · simpa only [hj1, Nat.mul_one] using hs.2.2

/-- Every corresponding pair of actual phase masses differs by9q. -/
theorem first152_lap_difference_rows (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Fin 76) :
    ∃ q : Int, -36 ≤ q ∧ q ≤ 36 ∧
      ((Q t.val).sum : Int) - (Q (t.val + 76)).sum = 9 * q := by
  have ht := t.isLt
  have h0 : t.val < 152 := by omega
  have h1 : t.val + 76 < 152 := by omega
  exact width18_lap_difference_row (Q t.val) (Q (t.val + 76))
    (hQ _ h0) (hQ _ h1)
    (first152_seams_bounded Q hE _ h0)
    (first152_seams_bounded Q hE _ h1)
    (first152_phase_residues Q hE t).1

#print axioms first152_phase_residues
#print axioms first152_mod3_rows
#print axioms first152_lap_difference_rows
end N152LapCharge.Physical

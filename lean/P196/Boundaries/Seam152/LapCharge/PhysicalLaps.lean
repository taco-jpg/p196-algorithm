import P196.Boundaries.Seam152.LapCharge.PhysicalStep
import P196.Boundaries.Seam152.CycleLift.Lift

/-! Actual modulo152 acceptance supplies both complete laps of the recovered
mass recurrence. The source at phase76 is Q76, and the target after phase151
is Q0. Neither seam-word equality nor a prescribed width is assumed. -/
namespace N152LapCharge.Physical

open MovingWall N76CycleLift N152Audit

set_option Elab.async false

def mass (Q : Nat → List Nat) (t : Nat) : Int := (Q (t % 152)).sum

theorem first152_mass_step (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Fin 76) (j : Fin 2) :
    mass Q (t.val + 76 * j.val + 1) % 9 =
      (2 * mass Q (t.val + 76 * j.val) + offset t.val) % 9 := by
  have ht := t.isLt
  have hj := j.isLt
  have ha : t.val + 76 * j.val < 152 := by omega
  have hbound := first152_seams_bounded Q hE
    ((t.val + 76 * j.val) % 152) (Nat.mod_lt _ (by decide))
  have he : mwedgeOK 10
      (localEdge (t.val + 76 * j.val)
        (Q ((t.val + 76 * j.val) % 152))
        (Q ((t.val + 76 * j.val + 1) % 152))) = true := hE _ ha
  have hc : mwedgeOK 10
      (localEdge t.val (Q ((t.val + 76 * j.val) % 152))
        (Q ((t.val + 76 * j.val + 1) % 152))) = true := by
    have hj01 : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj01 with hj0 | hj1
    · simpa only [hj0, Nat.mul_zero, Nat.add_zero] using he
    · apply (localEdge_shift76_variable t.val (by omega)
        (Q ((t.val + 76 * j.val) % 152))
        (Q ((t.val + 76 * j.val + 1) % 152)) hbound).mp
      simpa only [hj1, Nat.mul_one] using he
  exact accepted_mass_step t _ _ hc

theorem first152_lap_recurrences (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    (∀ n, n < 76 → mass Q (0 + n + 1) % 9 =
      (2 * mass Q (0 + n) + offset n) % 9) ∧
    (∀ n, n < 76 → mass Q (76 + n + 1) % 9 =
      (2 * mass Q (76 + n) + offset n) % 9) := by
  constructor
  · intro n hn
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using
      first152_mass_step Q hE ⟨n, hn⟩ ⟨0, by decide⟩
  · intro n hn
    simpa only [Nat.mul_one, Nat.add_comm n 76] using
      first152_mass_step Q hE ⟨n, hn⟩ ⟨1, by decide⟩

/-- Genuine two-lap original acceptance forces the root seam mass modulo3. -/
theorem first152_mass_root (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    (Q 76).sum % 9 = (Q 0).sum % 9 ∧ (Q 0).sum % 3 = 0 := by
  obtain ⟨h0, h1⟩ := first152_lap_recurrences Q hE
  have h := two_lap_root (mass Q) h0 h1 (by rfl)
  change ((Q 76).sum : Int) % 9 = ((Q 0).sum : Int) % 9 ∧
    ((Q 0).sum : Int) % 3 = 0 at h
  omega

/-- Corresponding phases have equal mass residues; the words may differ. -/
theorem first152_mass_phases (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (ht : t ≤ 76) :
    mass Q t % 9 = mass Q (76 + t) % 9 ∧
      mass Q t % 3 = advance t 0 % 3 := by
  obtain ⟨h0, h1⟩ := first152_lap_recurrences Q hE
  exact two_lap_phases (mass Q) h0 h1 (by rfl) t ht

#print axioms first152_mass_step
#print axioms first152_lap_recurrences
#print axioms first152_mass_root
#print axioms first152_mass_phases
end N152LapCharge.Physical

import P196.Boundaries.Seam228.CycleLift.Target
import P196.Boundaries.Seam228.CycleLift.ScalarCompatibility
import P196.Boundaries.Seam152.LapCharge.PhysicalStep

/-! The original228-phase target uses the same checked scalar law, with the
actual three-lap word sequence and its227→0 edge retained throughout. -/
namespace N228Construction

open MovingWall N76CycleLift N152LapCharge

set_option Elab.async false

def mass228 (Q : Nat → List Nat) (t : Nat) : Int := (Q (t % 228)).sum

theorem first228_mass_step (Q : Nat → List Nat) (hE : First228 Q)
    (t : Nat) (ht : t < 228) :
    mass228 Q (t + 1) % 9 = (2 * mass228 Q t + offset t) % 9 := by
  have hQ := first228_seams_bounded Q hE (t % 228) (Nat.mod_lt _ (by decide))
  have hc := (N76Fixture.localEdge_mod76 _ _ hQ t (by omega)).mp (hE t ht)
  have hr := N152LapCharge.Physical.accepted_mass_step
    ⟨t % 76, Nat.mod_lt _ (by decide)⟩
    (Q (t % 228)) (Q ((t + 1) % 228)) hc
  have hoff : offset (t % 76) = offset t := by
    simp only [offset, Nat.mod_mod]
  simpa only [mass228, hoff] using hr

private theorem lap_step (Q : Nat → List Nat) (hE : First228 Q) (j : Fin 3) :
    ∀ n, n < 76 → mass228 Q (76 * j.val + n + 1) % 9 =
      (2 * mass228 Q (76 * j.val + n) + offset n) % 9 := by
  intro n hn
  have hj := j.isLt
  have ht : 76 * j.val + n < 228 := by omega
  have hoff : offset (76 * j.val + n) = offset n := by
    unfold offset
    have hm : (76 * j.val + n) % 76 = n % 76 := by omega
    rw [hm]
  simpa only [hoff] using first228_mass_step Q hE (76 * j.val + n) ht

theorem first228_lap_return (Q : Nat → List Nat) (hE : First228 Q) (j : Fin 3) :
    mass228 Q (76 * j.val + 76) % 9 =
      (7 * mass228 Q (76 * j.val)) % 9 := by
  have h := recurrence_follows (mass228 Q) (76 * j.val) (lap_step Q hE j) 76 (by decide)
  rw [lap_formula] at h
  exact h

theorem first228_root_relations (Q : Nat → List Nat) (hE : First228 Q) :
    ((Q 76).sum : Int) % 9 = (7 * ((Q 0).sum : Int)) % 9 ∧
    ((Q 152).sum : Int) % 9 = (4 * ((Q 0).sum : Int)) % 9 ∧
    ((Q 0).sum : Int) % 9 = (7 * ((Q 152).sum : Int)) % 9 := by
  have h0 := first228_lap_return Q hE ⟨0, by decide⟩
  have h1 := first228_lap_return Q hE ⟨1, by decide⟩
  have h2 := first228_lap_return Q hE ⟨2, by decide⟩
  change ((Q 76).sum : Int) % 9 = (7 * ((Q 0).sum : Int)) % 9 at h0
  change ((Q 152).sum : Int) % 9 = (7 * ((Q 76).sum : Int)) % 9 at h1
  change ((Q 0).sum : Int) % 9 = (7 * ((Q 152).sum : Int)) % 9 at h2
  exact ⟨h0, by omega, h2⟩

/-- Conditional necessary root residues for the compatible mass2 class.
The accepted seam premise remains explicit and is not constructed here. -/
theorem first228_mass2_roots (Q : Nat → List Nat) (hE : First228 Q)
    (h0 : (Q 0).sum % 9 = 2) :
    (Q 76).sum % 9 = 5 ∧ (Q 152).sum % 9 = 8 := by
  have h := first228_root_relations Q hE
  omega

#print axioms first228_mass_step
#print axioms first228_lap_return
#print axioms first228_root_relations
#print axioms first228_mass2_roots
end N228Construction

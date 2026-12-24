import P196.Boundaries.Seam228.CycleLift.PhysicalMass
import P196.Boundaries.Seam152.LapCharge.Export

/-! Necessary affine mass rows for the actual228 target in root class2 mod9.
The existing76-step recurrence is used on each independently indexed lap.
There is no new literal residue table or numerical model in this module. -/
namespace N228Construction

open N152LapCharge

set_option Elab.async false

def Width18 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 228 → (Q t).length = 18

private theorem advance_three_blocks (j : Fin 3) (n : Nat) :
    advance (76 * j.val + n) 2 = advance n (advance (76 * j.val) 2) := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hj with hj | hj | hj
  · simp only [hj, Nat.mul_zero, Nat.zero_add, advance]
    exact advance_mod n 2
  · simpa only [hj, Nat.mul_one] using advance_shift76 2 n
  · rw [hj]
    change advance (152 + n) 2 = advance n (advance 152 2)
    have h0 := advance_shift76 2 (76 + n)
    have h1 := advance_shift76 (advance 76 2) n
    have h2 := advance_shift76 2 76
    have ha : 76 + (76 + n) = 152 + n := by omega
    rw [ha] at h0
    change advance 152 2 = advance 76 (advance 76 2) at h2
    exact h0.trans (h1.trans (congrArg (advance n) h2.symm))

private theorem mass2_block_root (Q : Nat → List Nat) (hE : First228 Q)
    (h0 : (Q 0).sum % 9 = 2) (j : Fin 3) :
    mass228 Q (76 * j.val) % 9 = advance (76 * j.val) 2 := by
  have hm := first228_mass2_roots Q hE h0
  have hs := mass2_scalar_lap_roots
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hj with hj | hj | hj
  · rw [hj]
    change ((Q 0).sum : Int) % 9 = advance 0 2
    omega
  · rw [hj]
    change ((Q 76).sum : Int) % 9 = advance 76 2
    omega
  · rw [hj]
    change ((Q 152).sum : Int) % 9 = advance 152 2
    omega

/-- Every actual phase has the residue obtained from the existing recurrence,
with root2. Acceptance is the original physical checker premise. -/
theorem first228_mass2_residue (Q : Nat → List Nat) (hE : First228 Q)
    (h0 : (Q 0).sum % 9 = 2) (t : Nat) (ht : t < 228) :
    ((Q t).sum : Int) % 9 = advance t 2 := by
  let j : Fin 3 := ⟨t / 76, by omega⟩
  let n := t % 76
  have hn : n < 76 := Nat.mod_lt _ (by decide)
  have hd : 76 * j.val + n = t := by dsimp [j, n]; omega
  have hstep : ∀ m, m < 76 →
      mass228 Q (76 * j.val + m + 1) % 9 =
        (2 * mass228 Q (76 * j.val + m) + offset m) % 9 := by
    intro m hm
    have hj := j.isLt
    have hmt : 76 * j.val + m < 228 := by omega
    have hoff : offset (76 * j.val + m) = offset m := by
      unfold offset
      have hmod : (76 * j.val + m) % 76 = m % 76 := by omega
      rw [hmod]
    simpa only [hoff] using first228_mass_step Q hE (76 * j.val + m) hmt
  have hf := recurrence_follows (mass228 Q) (76 * j.val) hstep n (by omega)
  rw [advance_mod n (mass228 Q (76 * j.val)), mass2_block_root Q hE h0 j] at hf
  rw [← advance_three_blocks j n, hd] at hf
  simpa only [mass228, Nat.mod_eq_of_lt ht] using hf

/-- Exact existential integer row for a width18 seam. The quotient is at most
36, and is at most35 whenever the phase residue is nonzero. -/
theorem first228_width18_mass2_row (Q : Nat → List Nat) (hE : First228 Q)
    (h0 : (Q 0).sum % 9 = 2) (hW : Width18 Q) (t : Nat) (ht : t < 228) :
    ∃ q : Int, 0 ≤ q ∧ q ≤ 36 ∧
      ((Q t).sum : Int) - 9 * q = advance t 2 ∧
      (advance t 2 ≠ 0 → q ≤ 35) := by
  have hr := first228_mass2_residue Q hE h0 t ht
  have hb := sum_bound (Q t) (first228_seams_bounded Q hE t ht)
  rw [hW t ht] at hb
  refine ⟨((Q t).sum : Int) / 9, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms first228_mass2_residue
#print axioms first228_width18_mass2_row
end N228Construction

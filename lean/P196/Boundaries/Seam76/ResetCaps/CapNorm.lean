import P196.Boundaries.Seam76.ResetCaps.CapData
import P196.Boundaries.Seam76.DeterministicSuccessor.NextSeam

namespace N228GuardedCaps

open Agent120.Neutral MovingWall N76CycleLift

set_option Elab.async false

def cappedWord (h b z : Nat) (M : List Nat) : List Nat :=
  [h, 18 * b] ++ (M ++ [0, z])

theorem cappedWord_length (h b z : Nat) (M : List Nat) :
    (cappedWord h b z M).length = M.length + 4 := by
  simp [cappedWord]

theorem cappedWord_bound (h b z : Nat) (M : List Nat)
    (hh : h ≤ 18) (hb : b ≤ 1) (hz : z ≤ 8)
    (hM : ∀ v ∈ M, v ≤ 18) : ∀ v ∈ cappedWord h b z M, v ≤ 18 := by
  intro v hv
  simp only [cappedWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (rfl | rfl) | hM' | rfl | rfl
  · exact hh
  · omega
  · exact hM v hM'
  · omega
  · omega

/-- The left cap resets the carry entering M to b; the right cap resets the
actual whole-word low exit to0, for every bounded middle word. -/
theorem capped_low_norm (h b z l : Nat) (M : List Nat)
    (hh : h ≤ 18) (hb : b ≤ 1) (hz : z ≤ 8) (hl : l ≤ 1)
    (hM : ∀ v ∈ M, v ≤ 18) :
    norm 10 (cappedWord h b z M) l =
      ([(h + l) % 10, (18 * b + (h + l) / 10) % 10] ++
        ((norm 10 M b).1 ++ [(norm 10 M b).2, z]), 0) := by
  have hp : (18 * b + (h + l) / 10) / 10 = b := by omega
  have hpre : norm 10 [h, 18 * b] l =
      ([(h + l) % 10, (18 * b + (h + l) / 10) % 10], b) := by
    simp only [norm, hp]
  have hc := norm_carry_le_one 10 (by decide) M b hM hb
  have hcdiv : (norm 10 M b).2 / 10 = 0 := by omega
  have hcmod : (norm 10 M b).2 % 10 = (norm 10 M b).2 := by omega
  have hzdiv : z / 10 = 0 := by omega
  have hzmod : z % 10 = z := by omega
  have htail : norm 10 [0, z] (norm 10 M b).2 = ([(norm 10 M b).2, z], 0) := by
    simp only [norm, Nat.zero_add, hcdiv, hcmod, Nat.add_zero, hzdiv, hzmod]
  rw [cappedWord, norm_append, hpre]
  simp only [Prod.fst, Prod.snd]
  rw [norm_append, htail]

/-- The right cap resets the carry entering the reversed M to0. The other
cap gives the exact high exit (h+b)/10; the middle carry remains actual. -/
theorem capped_high_norm (h b z r : Nat) (M : List Nat)
    (hb : b ≤ 1) (hzr : z + r < 10) (hM : ∀ v ∈ M, v ≤ 18) :
    norm 10 (cappedWord h b z M).reverse r =
      ([z + r, 0] ++ ((norm 10 M.reverse 0).1 ++
        [(18 * b + (norm 10 M.reverse 0).2) % 10, (h + b) % 10]), highExit h b) := by
  have hzrdiv : (z + r) / 10 = 0 := by omega
  have hzrmod : (z + r) % 10 = z + r := by omega
  have hpre : norm 10 [z, 0] r = ([z + r, 0], 0) := by
    simp only [norm, hzrdiv, hzrmod, Nat.add_zero]
  have hc := norm_carry_le_one 10 (by decide) M.reverse 0
    (fun v hv => hM v (List.mem_reverse.mp hv)) (by decide)
  have hp : (18 * b + (norm 10 M.reverse 0).2) / 10 = b := by omega
  have htail : norm 10 [18 * b, h] (norm 10 M.reverse 0).2 =
      ([(18 * b + (norm 10 M.reverse 0).2) % 10, (h + b) % 10], highExit h b) := by
    simp only [norm, hp, highExit]
  have hrev : (cappedWord h b z M).reverse = [z, 0] ++ (M.reverse ++ [18 * b, h]) := by
    simp [cappedWord, List.reverse_append, List.append_assoc]
  rw [hrev, norm_append, hpre]
  simp only [Prod.fst, Prod.snd]
  rw [norm_append, htail]

#print axioms cappedWord_length
#print axioms cappedWord_bound
#print axioms capped_low_norm
#print axioms capped_high_norm
end N228GuardedCaps

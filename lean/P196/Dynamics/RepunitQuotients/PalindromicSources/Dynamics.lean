import P196.Dynamics.RepunitQuotients.PalindromicSources.Source
import P196.Dynamics.RepunitQuotients.Renewal.Renewal

/-! The full nonempty palindromic-count family takes eleven actual additions
to the exponent-doubled guarded quotient, with no palindromic term en route. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

theorem source_first_sum (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) :
    step 10 (source counts) = val 10 (word (row 0) (countBlocks counts)) := by
  rw [step_eq_val_pairs 10 (by omega), source_pairword counts hne hpal]

theorem source_nonpal (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) : ¬ IsPal 10 (source counts) := by
  intro hp
  have h7 : 7 ∈ word (row 0) (countBlocks counts) := by simp [word, half, row]
  rw [← source_pairword counts hne hpal] at h7
  unfold pairs at h7
  unfold IsPal at hp
  rw [← hp, List.zipWith_self] at h7
  obtain ⟨d, _, hd⟩ := List.mem_map.mp h7
  omega

theorem source_exit_bound (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) :
    10 ^ (2 * width counts) ≤ step 10 (source counts) := by
  rw [source_first_sum counts hne hpal]
  have h := row_zero_overflow (countBlocks counts)
  rwa [row_zero_length, width_row counts hne] at h

theorem source_exits_guard (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) :
    (10 ^ width counts - 1) * 10 ^ width counts < step 10 (source counts) := by
  have hp : 0 < 10 ^ width counts := Nat.pow_pos (by omega)
  have hlt : (10 ^ width counts - 1) * 10 ^ width counts <
      10 ^ width counts * 10 ^ width counts :=
    Nat.mul_lt_mul_of_pos_right (by omega) hp
  have he : 10 ^ (2 * width counts) = 10 ^ width counts * 10 ^ width counts := by
    rw [show 2 * width counts = width counts + width counts by omega, Nat.pow_add]
  have h := source_exit_bound counts hne hpal
  rw [he] at h
  exact Nat.lt_of_lt_of_le hlt h

/-- The first addition is the actual guard exit; ten further additions finish the return. -/
theorem source_eleven_additions (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) :
    orbit 10 (source counts) 11 = 17039 * (10 ^ (2 * width counts) - 1) := by
  rw [show 11 = 1 + 10 by rfl, orbit_add]
  change orbit 10 (step 10 (source counts)) 10 = _
  rw [source_first_sum counts hne hpal, ten_addition_renewal, row_zero_length,
    width_row counts hne]

theorem source_all_nonpal (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (t : Nat) (ht : t ≤ 11) :
    ¬ IsPal 10 (orbit 10 (source counts) t) := by
  cases t with
  | zero => exact source_nonpal counts hne hpal
  | succ t =>
    rw [show t + 1 = 1 + t by omega, orbit_add]
    change ¬ IsPal 10 (orbit 10 (step 10 (source counts)) t)
    rw [source_first_sum counts hne hpal]
    exact renewal_nonpal _ _ (by omega)

theorem endpoint_guard (counts : List Nat) (hne : counts ≠ []) :
    0 < (17039 : Nat) ∧ 17039 < 10 ^ (2 * width counts) ∧ 17039 % 9 = 2 := by
  have hh := width_ge counts hne
  have hp := Nat.pow_le_pow_right (n := 10) (by omega) (show 5 ≤ 2 * width counts by omega)
  have hv : 10 ^ 5 = 100000 := by decide +kernel
  rw [hv] at hp
  omega

/-- Every nonempty palindromic count list realizes the complete source theorem,
without a restriction on the number, sizes, or arrangement of its blocks. -/
theorem guarded_palindromic_doubling (counts : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) :
    let h := width counts
    let q := quotient counts
    0 < q ∧ q < 10 ^ h ∧ q % 9 = 2 ∧
      (digits 10 ((10 ^ h - 1) * q)).length = 2 * h ∧
      (10 ^ h - 1) * 10 ^ h < step 10 ((10 ^ h - 1) * q) ∧
      orbit 10 ((10 ^ h - 1) * q) 11 = 17039 * (10 ^ (2 * h) - 1) ∧
      (∀ t, t ≤ 11 → ¬ IsPal 10 (orbit 10 ((10 ^ h - 1) * q) t)) ∧
      0 < (17039 : Nat) ∧ 17039 < 10 ^ (2 * h) ∧ 17039 % 9 = 2 := by
  dsimp only
  obtain ⟨hpos, hlt, hmod⟩ := source_guard counts
  refine ⟨hpos, hlt, hmod, ?_, ?_, ?_, ?_, endpoint_guard counts hne⟩
  · rw [← source_factorization, source_length]
  · rw [← source_factorization]
    exact source_exits_guard counts hne hpal
  · rw [← source_factorization]
    exact source_eleven_additions counts hne hpal
  · intro t ht
    rw [← source_factorization]
    exact source_all_nonpal counts hne hpal t ht

#print axioms source_first_sum
#print axioms source_eleven_additions
#print axioms source_all_nonpal
#print axioms guarded_palindromic_doubling

end PaperX07PalindromicSources

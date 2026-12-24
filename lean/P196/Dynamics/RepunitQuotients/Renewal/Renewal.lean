import P196.Dynamics.RepunitQuotients.Renewal.Source

/-!
# Eleven-addition exponent doubling at every even width at least 42

This is the constructive doubling claim of Sections 2–3 of `reports/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md`.
The source is a canonical guarded repunit multiple; its first addition exits the old guard;
eleven actual ordinary decimal additions reach the guarded quotient 17039 at exponent 2h;
and every term from the source through the endpoint is non-palindromic.
-/

namespace PaperX07Renewal

open Agent120.Neutral MultiCounterJunction LatticeBand

theorem source_first_sum (u v : Nat) :
    step 10 (source u v) = val 10 (word (row 0) (blockString u v)) := by
  rw [step_eq_val_pairs 10 (by omega), source_pairword]

theorem source_nonpal (u v : Nat) : ¬ IsPal 10 (source u v) := by
  intro hp
  have h7 : 7 ∈ word (row 0) (blockString u v) := by simp [word, half, row]
  rw [← source_pairword] at h7
  unfold pairs at h7
  unfold IsPal at hp
  rw [← hp, List.zipWith_self] at h7
  obtain ⟨d, _, hd⟩ := List.mem_map.mp h7
  omega

/-- Row zero normalizes with overflow at every block width. -/
theorem row_zero_overflow (bs : List Bool) :
    10 ^ (word (row 0) bs).length ≤ val 10 (word (row 0) bs) := by
  let K := [4, 7, 16, 9, 3, 0, 18] ++ (blocks (row 0) bs ++ (row 0).R)
  have hh : half (row 0) bs = 16 :: K := rfl
  have hw : word (row 0) bs = ((16 :: K) ++ K.reverse) ++ [16] := by
    unfold word
    rw [hh]
    change (16 :: K) ++ (16 :: K).reverse = _
    rw [List.reverse_cons, List.append_assoc]
  rw [hw, val_append]
  simp only [List.length_append, List.length_singleton, Nat.pow_succ,
    val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
  omega

theorem source_exit_bound (u v : Nat) :
    10 ^ (2 * sourceWidth u v) ≤ step 10 (source u v) := by
  rw [source_first_sum]
  have h := row_zero_overflow (blockString u v)
  rw [row_zero_length, width_blockString] at h
  have he : 28 + 2 * (16 * u + 6 * v) = 2 * sourceWidth u v := by unfold sourceWidth; omega
  rwa [he] at h

/-- The very first addition is already beyond every quotient allowed by the old guard. -/
theorem source_exits_guard (u v : Nat) :
    (10 ^ sourceWidth u v - 1) * 10 ^ sourceWidth u v < step 10 (source u v) := by
  have hp : 0 < 10 ^ sourceWidth u v := Nat.pow_pos (by omega)
  have hlt : (10 ^ sourceWidth u v - 1) * 10 ^ sourceWidth u v <
      10 ^ sourceWidth u v * 10 ^ sourceWidth u v :=
    Nat.mul_lt_mul_of_pos_right (by omega) hp
  have he : 10 ^ (2 * sourceWidth u v) = 10 ^ sourceWidth u v * 10 ^ sourceWidth u v := by
    rw [show 2 * sourceWidth u v = sourceWidth u v + sourceWidth u v by omega, Nat.pow_add]
  have h := source_exit_bound u v
  rw [he] at h
  exact Nat.lt_of_lt_of_le hlt h

/-- Eleven additions count the exit addition from the constructed guarded source. -/
theorem source_eleven_additions (u v : Nat) :
    orbit 10 (source u v) 11 = 17039 * (10 ^ (2 * sourceWidth u v) - 1) := by
  rw [show 11 = 1 + 10 by rfl, orbit_add]
  change orbit 10 (step 10 (source u v)) 10 = _
  rw [source_first_sum, ten_addition_renewal, row_zero_length, width_blockString]
  congr 3
  unfold sourceWidth
  omega

theorem source_all_nonpal (u v t : Nat) (ht : t ≤ 11) :
    ¬ IsPal 10 (orbit 10 (source u v) t) := by
  cases t with
  | zero => exact source_nonpal u v
  | succ t =>
      rw [show t + 1 = 1 + t by omega, orbit_add]
      change ¬ IsPal 10 (orbit 10 (step 10 (source u v)) t)
      rw [source_first_sum]
      exact renewal_nonpal _ _ (by omega)

theorem endpoint_guard (u v : Nat) :
    0 < (17039 : Nat) ∧ 17039 < 10 ^ (2 * sourceWidth u v) ∧ 17039 % 9 = 2 := by
  have hh : 5 ≤ 2 * sourceWidth u v := by unfold sourceWidth; omega
  have hp := Nat.pow_le_pow_right (n := 10) (by omega) hh
  have hv : 10 ^ 5 = 100000 := by decide +kernel
  rw [hv] at hp
  omega

/-- The paper's three arithmetic progressions cover all even widths from 42 onward. -/
theorem covered_widths (h : Nat) (hh : 42 ≤ h) (he : h % 2 = 0) :
    ∃ u v, u ≤ 2 ∧ sourceWidth u v = h := by
  have hc : h % 6 = 0 ∨ h % 6 = 2 ∨ h % 6 = 4 := by omega
  rcases hc with hc | hc | hc
  · refine ⟨1, (h - 30) / 6, by omega, ?_⟩
    unfold sourceWidth
    omega
  · refine ⟨0, (h - 14) / 6, by omega, ?_⟩
    unfold sourceWidth
    omega
  · refine ⟨2, (h - 46) / 6, by omega, ?_⟩
    unfold sourceWidth
    omega

/-- Full all-width exponent-doubling existence claim, with the actual source, exit, guard,
    ordinary numeric orbit, and non-palindromicity of every term through the endpoint. -/
theorem guarded_eleven_addition_doubling (h : Nat) (hh : 42 ≤ h) (he : h % 2 = 0) :
    ∃ q : Nat,
      0 < q ∧ q < 10 ^ h ∧ q % 9 = 2 ∧
      (digits 10 ((10 ^ h - 1) * q)).length = 2 * h ∧
      (10 ^ h - 1) * 10 ^ h < step 10 ((10 ^ h - 1) * q) ∧
      orbit 10 ((10 ^ h - 1) * q) 11 = 17039 * (10 ^ (2 * h) - 1) ∧
      (∀ t, t ≤ 11 → ¬ IsPal 10 (orbit 10 ((10 ^ h - 1) * q) t)) ∧
      0 < (17039 : Nat) ∧ 17039 < 10 ^ (2 * h) ∧ 17039 % 9 = 2 := by
  obtain ⟨u, v, _, hwidth⟩ := covered_widths h hh he
  have hfactor := source_factorization u v
  rw [hwidth] at hfactor
  refine ⟨quotient u v, ?_⟩
  obtain ⟨hpos, hlt, hmod⟩ := source_guard u v
  rw [hwidth] at hlt
  refine ⟨hpos, hlt, hmod, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hfactor, source_length, hwidth]
  · rw [← hfactor, ← hwidth]
    exact source_exits_guard u v
  · rw [← hfactor, ← hwidth]
    exact source_eleven_additions u v
  · intro t ht
    rw [← hfactor]
    exact source_all_nonpal u v t ht
  · simpa only [hwidth] using endpoint_guard u v

#print axioms source_eleven_additions
#print axioms source_all_nonpal
#print axioms guarded_eleven_addition_doubling

end PaperX07Renewal

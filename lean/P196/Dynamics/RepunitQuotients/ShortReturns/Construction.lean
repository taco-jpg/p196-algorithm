import P196.Dynamics.RepunitQuotients.ShortReturns.Source

/-!
# Guarded three-addition returns at every width at least three

This proves the existence direction in Section 5 of the repaired first-exit report.
It does not assert that every return has this shape or that fewer additions are impossible.
-/

namespace PaperX07ShortReturns

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

theorem first_sum (C : List Nat) (k : Nat) (hC : ∀ d ∈ C, d < 10)
    (hpal : C.reverse = C) (hlen : C.length = k + 1) :
    step 10 (seed C) = val 10 (rowWord 0 k) := by
  rw [step_eq_val_pairs 10 (by omega), seed_pairword C k hC hpal hlen]

theorem three_steps (C : List Nat) (k : Nat) (hC : ∀ d ∈ C, d < 10)
    (hpal : C.reverse = C) (hlen : C.length = k + 1) :
    orbit 10 (seed C) 3 = (10 ^ (k + 4) - 1) * (11 * 10 ^ (k + 2)) := by
  rw [show 3 = 1 + 2 by rfl, orbit_add]
  change orbit 10 (step 10 (seed C)) 2 = _
  rw [first_sum C k hC hpal hlen, row_two_steps, final_value]

theorem four_terms_nonpal (C : List Nat) (k : Nat) (hC : ∀ d ∈ C, d < 10)
    (hpal : C.reverse = C) (hlen : C.length = k + 1) (t : Nat) (ht : t ≤ 3) :
    ¬ IsPal 10 (orbit 10 (seed C) t) := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact seed_nonpal C hC
  · change ¬ IsPal 10 (step 10 (seed C))
    rw [first_sum C k hC hpal hlen]
    exact (row_step 0 k (by omega)).1
  · change ¬ IsPal 10 (step 10 (step 10 (seed C)))
    rw [first_sum C k hC hpal hlen, (row_step 0 k (by omega)).2]
    exact (row_step 1 k (by omega)).1
  · change ¬ IsPal 10 (step 10 (step 10 (step 10 (seed C))))
    rw [first_sum C k hC hpal hlen, (row_step 0 k (by omega)).2, (row_step 1 k (by omega)).2]
    exact final_nonpal k

theorem row_zero_length (k : Nat) : (rowWord 0 k).length = 2 * (k + 3) := by
  unfold rowWord word half
  rw [short_blocks]
  simp [shortRow, optList]
  omega

theorem row_zero_overflow (k : Nat) : 10 ^ (2 * (k + 3)) ≤ val 10 (rowWord 0 k) := by
  rw [← row_zero_length]
  let K := [9] ++ (List.replicate k 9 ++ [4])
  have hh : half (shortRow 0) (List.replicate k false) = 14 :: K := by
    unfold half
    rw [short_blocks]
    rfl
  have hw : rowWord 0 k = ((14 :: K) ++ K.reverse) ++ [14] := by
    unfold rowWord word
    rw [hh]
    change (14 :: K) ++ (14 :: K).reverse = _
    rw [List.reverse_cons, List.append_assoc]
  rw [hw, val_append]
  simp only [List.length_append, List.length_singleton, Nat.pow_succ,
    val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
  omega

theorem seed_exits (C : List Nat) (k : Nat) (hC : ∀ d ∈ C, d < 10)
    (hpal : C.reverse = C) (hlen : C.length = k + 1) :
    (10 ^ seedWidth C - 1) * 10 ^ seedWidth C < step 10 (seed C) := by
  have hw : seedWidth C = k + 3 := by unfold seedWidth; omega
  rw [hw, first_sum C k hC hpal hlen]
  have hp : 0 < 10 ^ (k + 3) := Nat.pow_pos (by omega)
  have hh : (10 ^ (k + 3) - 1) * 10 ^ (k + 3) < 10 ^ (k + 3) * 10 ^ (k + 3) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hp
  have he : 10 ^ (2 * (k + 3)) = 10 ^ (k + 3) * 10 ^ (k + 3) := by
    rw [show 2 * (k + 3) = (k + 3) + (k + 3) by omega, Nat.pow_add]
  have ho := row_zero_overflow k
  rw [he] at ho
  exact Nat.lt_of_lt_of_le hh ho

theorem return_quotient_guard (h : Nat) (hh : 3 ≤ h) :
    0 < 11 * 10 ^ (h - 1) ∧ 11 * 10 ^ (h - 1) < 10 ^ (h + 1) ∧
      (11 * 10 ^ (h - 1)) % 9 = 2 := by
  have hp : 0 < 10 ^ (h - 1) := Nat.pow_pos (by omega)
  have hm := ten_power_mod9 (h - 1)
  have he : 10 ^ (h + 1) = 100 * 10 ^ (h - 1) := by
    rw [show h + 1 = (h - 1) + 2 by omega, Nat.pow_add]
    simp [Nat.mul_comm]
  rw [he]
  omega

/-- Actual guarded input, immediate exit, three ordinary additions, and safety at all four terms.
    This is the full existence claim, without a minimality or uniqueness assertion. -/
theorem guarded_three_addition_return (h : Nat) (hh : 3 ≤ h) :
    ∃ q : Nat,
      0 < q ∧ q < 10 ^ h ∧ q % 9 = 2 ∧
      (digits 10 ((10 ^ h - 1) * q)).length = 2 * h ∧
      (10 ^ h - 1) * 10 ^ h < step 10 ((10 ^ h - 1) * q) ∧
      orbit 10 ((10 ^ h - 1) * q) 3 = (10 ^ (h + 1) - 1) * (11 * 10 ^ (h - 1)) ∧
      (∀ t, t ≤ 3 → ¬ IsPal 10 (orbit 10 ((10 ^ h - 1) * q) t)) ∧
      0 < 11 * 10 ^ (h - 1) ∧ 11 * 10 ^ (h - 1) < 10 ^ (h + 1) ∧
      (11 * 10 ^ (h - 1)) % 9 = 2 := by
  let k := h - 3
  obtain ⟨C, hlen, hpal, hC, hmod⟩ := middle_exists k
  have hw : seedWidth C = h := by unfold seedWidth; dsimp [k] at hlen; omega
  have hk4 : k + 4 = h + 1 := by dsimp [k]; omega
  have hk2 : k + 2 = h - 1 := by dsimp [k]; omega
  have hf := seed_factorization C hC
  rw [hw] at hf
  obtain ⟨hp, hlt, hm⟩ := seed_guard C hC hmod
  rw [hw] at hlt
  refine ⟨seedQuotient C, hp, hlt, hm, ?_, ?_, ?_, ?_, return_quotient_guard h hh⟩
  · rw [← hf, seed_actual_digits C hC]
    simp only [seedDigits, List.length_append, comp_length, complement_length, hw]
    omega
  · rw [← hf, ← hw]
    exact seed_exits C k hC hpal hlen
  · rw [← hf, three_steps C k hC hpal hlen, hk4, hk2]
  · intro t ht
    rw [← hf]
    exact four_terms_nonpal C k hC hpal hlen t ht

#print axioms row_two_steps
#print axioms final_value
#print axioms seed_pairword
#print axioms guarded_three_addition_return

end PaperX07ShortReturns

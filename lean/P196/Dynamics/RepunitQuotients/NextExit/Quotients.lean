import P196.Dynamics.RepunitQuotients.NextExit.Blocks

/-! Exact all-width quotient evolution from the universal shortest-return output. -/

namespace PaperX07NextExit

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass

theorem leading_threshold (n : Nat) : 10 ^ (n + 3) = 10 * scale n := by
  rw [show n + 3 = (n + 2) + 1 by omega, Nat.pow_add]
  simp [scale, Nat.mul_comm]

theorem param_bounds (n t : Nat) (ht : 1 ≤ t) (hu : t ≤ 8) :
    10 * scale n < param n t ∧ param n t < 100 * scale n := by
  have hs := scale_ge n
  have hl := Nat.mul_le_mul_right (scale n - 1) (show 11 ≤ 11 * t by omega)
  have hh := Nat.mul_le_mul_right (scale n - 1) (show 11 * t ≤ 88 by omega)
  unfold param
  omega

theorem initial_guard (n : Nat) : Guarded (n + 4) (initial n) := by
  have hs := scale_ge n
  have hm : initial n % 9 = 2 := by
    simp [initial, scale, Nat.mul_mod, ten_pow_mod9]
  rw [Guarded, initial, threshold]
  exact ⟨by omega, by omega, hm⟩

theorem param_guard (n t : Nat) (ht : 1 ≤ t) (hu : t ≤ 8) :
    Guarded (n + 4) (param n t) := by
  have hb := param_bounds n t ht hu
  have hs := scale_ge n
  have hm : (scale n - 1) % 9 = 0 := by
    have he := congrArg (fun x => x % 9)
      (Nat.sub_add_cancel (show 1 ≤ scale n by omega))
    change (scale n - 1 + 1) % 9 = scale n % 9 at he
    rw [Nat.add_mod] at he
    have hscale : scale n % 9 = 1 := ten_pow_mod9 (n + 2)
    rw [hscale] at he
    have hr := Nat.mod_lt (scale n - 1) (by decide : 0 < 9)
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [threshold]
    exact hb.2
  · simp [param, Nat.add_mod, Nat.mul_mod, hm]

theorem initial_reverse (n : Nat) :
    paddedReverse (n + 4) (10 ^ (n + 4) - initial n) = 98 := by
  have hs := scale_ge n
  have hc : 10 ^ (n + 4) - initial n = scale n * 89 := by
    rw [threshold, initial]
    omega
  rw [hc, scale, show n + 4 = (n + 2) + 2 by omega,
    reverse_low_zeros (n + 2) 2 89 (by decide)]
  decide

theorem initial_step (n : Nat) : quotientStep (initial n) = param n 1 := by
  have hs := scale_ge n
  have hl : decimalLength (initial n) = n + 4 := by
    apply full_decimal_length (n + 4) (initial n) (by omega)
    · rw [show n + 4 - 1 = n + 3 by omega, leading_threshold, initial]
      omega
    · exact (initial_guard n).2.1
  rw [quotientStep, hl, initial_reverse]
  have hp := param_balance n 1
  simp only [Nat.mul_one] at hp
  unfold initial
  omega

/-- The literal block reversal supplies the scalar doubling law, with the actual digit length. -/
theorem param_step (n t : Nat) (ht : 1 ≤ t) (hu : t ≤ 8) :
    quotientStep (param n t) = param n (2 * t) := by
  have hb := param_bounds n t ht hu
  have hl : decimalLength (param n t) = n + 4 := by
    apply full_decimal_length (n + 4) (param n t) (by omega)
    · rw [show n + 4 - 1 = n + 3 by omega, leading_threshold]
      exact hb.1
    · rw [threshold]
      exact hb.2
  have hr := complement_reverse_balance n t ht hu
  rw [quotientStep, hl]
  have hm : 11 * (2 * t) * (scale n - 1) = 2 * (11 * t * (scale n - 1)) := by
    ac_rfl
  unfold param at hr ⊢
  rw [hm]
  omega

theorem quotient_chain (n : Nat) :
    quotientOrbit (initial n) 1 = param n 1 ∧
    quotientOrbit (initial n) 2 = param n 2 ∧
    quotientOrbit (initial n) 3 = param n 4 ∧
    quotientOrbit (initial n) 4 = param n 8 ∧
    quotientOrbit (initial n) 5 = param n 16 := by
  have h1 : quotientOrbit (initial n) 1 = param n 1 := initial_step n
  have h2 : quotientOrbit (initial n) 2 = param n 2 := by
    change quotientStep (quotientOrbit (initial n) 1) = _
    rw [h1]
    exact param_step n 1 (by decide) (by decide)
  have h3 : quotientOrbit (initial n) 3 = param n 4 := by
    change quotientStep (quotientOrbit (initial n) 2) = _
    rw [h2]
    exact param_step n 2 (by decide) (by decide)
  have h4 : quotientOrbit (initial n) 4 = param n 8 := by
    change quotientStep (quotientOrbit (initial n) 3) = _
    rw [h3]
    exact param_step n 4 (by decide) (by decide)
  have h5 : quotientOrbit (initial n) 5 = param n 16 := by
    change quotientStep (quotientOrbit (initial n) 4) = _
    rw [h4]
    exact param_step n 8 (by decide) (by decide)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem guarded_through_four (n j : Nat) (hj : j ≤ 4) :
    Guarded (n + 4) (quotientOrbit (initial n) j) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := quotient_chain n
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact initial_guard n
  · rw [h1]; exact param_guard n 1 (by decide) (by decide)
  · rw [h2]; exact param_guard n 2 (by decide) (by decide)
  · rw [h3]; exact param_guard n 4 (by decide) (by decide)
  · rw [h4]; exact param_guard n 8 (by decide) (by decide)

theorem exit_value (n : Nat) : param n 16 = 176 * scale n - 66 := by
  have hp := param_balance n 16
  omega

theorem fifth_is_exit (n : Nat) :
    10 ^ (n + 4) < quotientOrbit (initial n) 5 := by
  rw [(quotient_chain n).2.2.2.2, exit_value, threshold]
  have hs := scale_ge n
  omega

end PaperX07NextExit

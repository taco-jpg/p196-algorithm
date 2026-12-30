import P196.CarryPreimageTransducers.ZeroPartnerReset.Reset

/-! Sharp examples for every q >= 1, in the existing exact carry transducer. -/
namespace P196.PaperZeroPartnerReset
open MultiCounterJunction

def sharpValue (j : Nat) : Nat := 2 ^ (j + 1) - 2

private theorem power_ge_two (j : Nat) : 2 ≤ 2 ^ (j + 1) := by
  have h := Nat.pow_le_pow_of_le (a := 2) (by omega) (show 1 ≤ j + 1 by omega)
  simpa using h

theorem sharp_recurrence (j : Nat) : sharpValue (j + 1) = 2 * sharpValue j + 2 := by
  have hp := power_ge_two j
  simp only [sharpValue, Nat.pow_succ]
  have hp' : 0 < 2 ^ j := Nat.pow_pos (by omega)
  omega

private theorem sharp_below {q j : Nat} (hj : j < q) :
    sharpValue j + 1 < 2 ^ (q + 1) - 1 := by
  have hlt := Nat.pow_lt_pow_of_lt (a := 2) (by omega) (show j + 1 < q + 1 by omega)
  have hp := power_ge_two j
  unfold sharpValue
  omega

/-- Every subthreshold example is an actual exact carry-transducer path. -/
theorem sharp_nongrowth_steps (q : Nat) :
    ∀ j, j < q → ∃ u : TState,
      TStep (2 ^ (q + 1) - 1) 0 (sharpValue j) (sharpValue (j + 1))
        ⟨1, 0, 0, false⟩ u := by
  intro j hj
  have hlt := sharp_below hj
  have hrec := sharp_recurrence j
  refine ⟨⟨0, 1, sharpValue j + 1, false⟩, 1, by omega, ?_, ?_, ?_⟩
  · exact Nat.div_eq_of_lt hlt
  · change sharpValue (j + 1) =
      (sharpValue j + 1) % (2 ^ (q + 1) - 1) +
      (sharpValue j + 1) % (2 ^ (q + 1) - 1)
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

/-- The forbidden carry becomes possible at b = 2^(q+1)-1. -/
theorem threshold_sharp (q : Nat) (hq : 1 ≤ q) :
    let b := 2 ^ (q + 1) - 1
    2 ≤ b ∧ sharpValue 0 = 0 ∧
      (∀ j, j < q → ∃ u : TState,
        TStep b 0 (sharpValue j) (sharpValue (j + 1)) ⟨1, 0, 0, false⟩ u) ∧
      (sharpValue q + 1) / b = 1 := by
  have hp : 4 ≤ 2 ^ (q + 1) := by
    have h := Nat.pow_le_pow_of_le (a := 2) (by omega) (show 2 ≤ q + 1 by omega)
    simpa using h
  dsimp
  refine ⟨by omega, by decide, sharp_nongrowth_steps q, ?_⟩
  have he : sharpValue q + 1 = 2 ^ (q + 1) - 1 := by unfold sharpValue; omega
  rw [he]
  exact Nat.div_self (by omega)

/-- The initial two-column reset pattern itself is realizable at every b >= 2. -/
theorem reset_pattern_exists (b : Nat) (hb : 2 ≤ b) :
    (∃ u : TState, TStep b 1 (b - 1) (b - 1) ⟨0, 0, 0, false⟩ u) ∧
    (∃ u : TState, TStep b 0 (b - 1) 0 ⟨1, 1, 0, false⟩ u) := by
  have hlt : b - 1 < b := by omega
  have he : b - 1 + 1 = b := by omega
  constructor
  · refine ⟨⟨0, 0, b - 1, true⟩, 0, by omega, ?_, ?_, ?_⟩
    · simpa using Nat.div_eq_of_lt hlt
    · simp [Nat.mod_eq_of_lt hlt]
    · simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, show b - 1 ≠ 0 by omega]
  · refine ⟨⟨1, 1, 0, false⟩, 1, by omega, ?_, ?_, ?_⟩
    · simp [he, Nat.div_self (show 0 < b by omega)]
    · simp [he]
    · simp [he, Nat.div_self (show 0 < b by omega)]

end P196.PaperZeroPartnerReset

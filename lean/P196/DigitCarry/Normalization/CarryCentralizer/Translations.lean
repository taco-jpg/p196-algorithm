import P196.DigitCarry.Normalization.CarryCentralizer.OrdinarySymmetries
import P196.Dynamics.Predecessors.ZeroEndingPredecessorParity.Reversal

/-! The eventual additive-translation claim in Q09, using ordinary integer
reversal and its existing canonical-digit involution theorem. -/
namespace P196.PaperCarryCentralizer

/-- No positive fixed additive shift commutes with ordinary decimal
reverse-and-add, even if commutation is only required above a threshold. -/
theorem eventual_additive_shift_is_zero (c N : Nat)
    (hcomm : ∀ n, N ≤ n →
      Lychrel196.step (n + c) = Lychrel196.step n + c) : c = 0 := by
  let n := 10 * N + if c % 10 = 9 then 2 else 1
  have hn : N ≤ n := by
    by_cases hc : c % 10 = 9 <;> simp only [n, hc, ite_true, ite_false] <;> omega
  have hp : 0 < n := by
    by_cases hc : c % 10 = 9 <;> simp only [n, hc, ite_true, ite_false] <;> omega
  have hu : n % 10 ≠ 0 := by
    by_cases hc : c % 10 = 9 <;> simp [n, hc, Nat.add_mod, Nat.mul_mod]
  have hv : (n + c) % 10 ≠ 0 := by
    have hcBound : c % 10 < 10 := Nat.mod_lt c (by decide)
    by_cases hc : c % 10 = 9
    · simp [n, hc, Nat.add_mod, Nat.mul_mod]
    · have hunit : n % 10 = 1 := by simp [n, hc, Nat.add_mod, Nat.mul_mod]
      rw [Nat.add_mod, hunit]
      omega
  have hr : Lychrel196.reverse10 (n + c) = Lychrel196.reverse10 n := by
    have h := hcomm n hn
    simp only [Lychrel196.step] at h
    omega
  have hri := congrArg Lychrel196.reverse10 hr
  rw [ZeroEndingPredecessorParity.reverse10_involutive_of_units_ne_zero
      (n + c) (by omega) hv,
    ZeroEndingPredecessorParity.reverse10_involutive_of_units_ne_zero n hp hu] at hri
  omega

theorem eventual_additive_shift_iff (c N : Nat) :
    (∀ n, N ≤ n → Lychrel196.step (n + c) = Lychrel196.step n + c) ↔ c = 0 := by
  constructor
  · exact eventual_additive_shift_is_zero c N
  · intro hc
    simp [hc]

/-- The negative-translation direction, stated without truncated subtraction
in the commutation equality; the domain explicitly lies above the shift. -/
theorem eventual_subtractive_shift_is_zero (c N : Nat)
    (hcomm : ∀ n, N ≤ n → c ≤ n →
      Lychrel196.step (n - c) + c = Lychrel196.step n) : c = 0 := by
  apply eventual_additive_shift_is_zero c N
  intro n hn
  have hh := hcomm (n + c) (by omega) (by omega)
  simpa only [Nat.add_sub_cancel] using hh.symm

theorem eventual_subtractive_shift_iff (c N : Nat) :
    (∀ n, N ≤ n → c ≤ n →
      Lychrel196.step (n - c) + c = Lychrel196.step n) ↔ c = 0 := by
  constructor
  · exact eventual_subtractive_shift_is_zero c N
  · intro hc
    simp [hc]

end P196.PaperCarryCentralizer

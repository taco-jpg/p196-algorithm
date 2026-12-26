import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Basic
import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Complement

/-! Exact safety at the first X07 guard exit. -/

namespace X07GuardBridge
open DecimalDigits ExactLengthResidues Lychrel196

theorem guarded_step_palindrome_iff (d : Nat → Nat) (m k : Nat)
    (hm : 0 < m) (hd : ∀ i, i < m → d i ≤ 9)
    (hl : d (m - 1) ≤ 8) :
    Palindrome (step (value (guardedDigits d m k) (m + k + m))) ↔
      k = 0 ∧ ∀ i, i < m → d i = d (m - 1 - i) := by
  by_cases hk : k = 0
  · subst k
    have hlen : m + 0 + m = 2 * m := by omega
    rw [hlen]
    have hdg : ∀ i, i < 2 * m → guardedDigits d m 0 i ≤ 9 := by
      intro i hi
      exact guardedDigits_bounded d m 0 hd i (by omega)
    have hlg : 0 < guardedDigits d m 0 (2 * m - 1) := by
      simpa only [Nat.add_zero, Nat.two_mul] using guardedDigits_leading d m 0 hm hl
    have hcg : ∀ i, i < m →
        guardedDigits d m 0 i + guardedDigits d m 0 (m + i) = 9 := by
      intro i hi
      have hb := hd i hi
      simp only [guardedDigits, joinDigits, hi, if_true,
        show ¬ m + i < m by omega, if_false, Nat.add_sub_cancel_left,
        Nat.not_lt_zero, Nat.sub_zero, nineComp]
      omega
    rw [complement_halves_step_palindrome_iff (guardedDigits d m 0) m hm hdg hlg hcg]
    simp only [true_and]
    constructor <;> intro hs i hi
    · have hj : m - 1 - i < m := by omega
      simpa only [guardedDigits, joinDigits, hi, if_true, hj] using hs i hi
    · have hj : m - 1 - i < m := by omega
      simpa only [guardedDigits, joinDigits, hi, if_true, hj] using hs i hi
  · have hL : 0 < m + k + m := by omega
    have hi : m < m + k + m := by omega
    have ha : guardedDigits d m k m = 9 := by
      simp [guardedDigits, joinDigits, show 0 < k by omega]
    have hb : guardedDigits d m k (m + k + m - 1 - m) = 9 := by
      have he : m + k + m - 1 - m = m + k - 1 := by omega
      rw [he]
      simp only [guardedDigits, joinDigits,
        show ¬ m + k - 1 < m by omega, if_false,
        show m + k - 1 - m < k by omega, if_true]
    have hn := step_nonpal_of_mirrored_nines (guardedDigits d m k) (m + k + m) m
      hL (guardedDigits_bounded d m k hd) (guardedDigits_leading d m k hm hl) hi ha hb
    simp only [hk, false_and, iff_false]
    exact hn

theorem paddedReverse_eq_iff (m a : Nat) (ha : a < 10 ^ m) :
    paddedReverse m a = a ↔
      ∀ i, i < m → paddedDigits a i = paddedDigits a (m - 1 - i) := by
  have hv := paddedDigits_value a m ha
  constructor
  · intro he
    have he' : value (paddedDigits a) m = value (reflected (paddedDigits a) m) m := by
      simpa only [paddedReverse, hv] using he.symm
    exact value_injective (paddedDigits a) (reflected (paddedDigits a) m) m
      (fun i _ => paddedDigits_bound a i)
      (fun i _ => paddedDigits_bound a (m - 1 - i)) he'
  · intro hs
    unfold paddedReverse
    exact ((value_congr _ _ m hs).symm).trans hv

/-- Complete palindrome criterion for the next actual integer addition,
including the case where it leaves the guarded range. -/
theorem step_repunit_mul_palindrome_iff (h m q : Nat) (hm : 0 < m) (hmh : m ≤ h)
    (hlo : 10 ^ (m - 1) < q) (hhi : q < 10 ^ m) :
    Palindrome (step ((10 ^ h - 1) * q)) ↔
      m = h ∧ paddedReverse m (10 ^ m - q) = 10 ^ m - q := by
  let d := paddedDigits (10 ^ m - q)
  let k := h - m
  have hp : 0 < 10 ^ (m - 1) := Nat.pow_pos (by decide)
  have hq : 0 < q := by omega
  have hmk : m + k = h := by dsimp [k]; omega
  have hd : ∀ i, i < m → d i ≤ 9 := fun i _ => paddedDigits_bound _ i
  have hab : 10 ^ m - q < 10 ^ m := by omega
  have ha : value d m + q = 10 ^ m := by
    rw [paddedDigits_value _ _ hab]
    omega
  have hl := complement_leading_lt_nine d m q hm hd ha hlo
  have hval : value (guardedDigits d m k) (m + k + m) = (10 ^ h - 1) * q := by
    calc
      _ = (10 ^ (m + k) - 1) * q := guardedDigits_source d m k q hd ha
      _ = _ := by rw [hmk]
  rw [← hval, guarded_step_palindrome_iff d m k hm hd hl]
  rw [paddedReverse_eq_iff m (10 ^ m - q) hab]
  have hk : k = 0 ↔ m = h := by dsimp [k]; omega
  exact and_congr hk Iff.rfl

/-- The exit inequality has no one-unit ambiguity because reflection preserves
the residue modulo nine. -/
theorem exit_iff_reversal_ge (h q : Nat) (hq : 0 < q) (hhi : q < 10 ^ h) :
    10 ^ h ≤ q + 1 + paddedReverse h (10 ^ h - q) ↔
      10 ^ h - q ≤ paddedReverse h (10 ^ h - q) := by
  have ha : 10 ^ h - q < 10 ^ h := by omega
  have hc := paddedReverse_mod9 h (10 ^ h - q) ha
  omega

/-- A nonpalindromic full-width exit is exactly a strictly positive padded
reversal difference. Both sides describe ordinary integer arithmetic. -/
theorem nonpal_exit_iff (h q : Nat) (hh : 0 < h)
    (hlo : 10 ^ (h - 1) < q) (hhi : q < 10 ^ h)
    (hexit : 10 ^ h ≤ q + 1 + paddedReverse h (10 ^ h - q)) :
    ¬ Palindrome (step ((10 ^ h - 1) * q)) ↔
      10 ^ h - q < paddedReverse h (10 ^ h - q) := by
  have hp : 0 < 10 ^ (h - 1) := Nat.pow_pos (by decide)
  have hq : 0 < q := by omega
  have he := (exit_iff_reversal_ge h q hq hhi).mp hexit
  rw [step_repunit_mul_palindrome_iff h h q hh (by omega) hlo hhi]
  simp only [true_and]
  omega

/-- If the full-width next step is palindromic, it is precisely the all-nines
integer with twice the exponent. -/
theorem palindrome_exit_value (h q : Nat) (hh : 0 < h)
    (hlo : 10 ^ (h - 1) < q) (hhi : q < 10 ^ h)
    (hpal : Palindrome (step ((10 ^ h - 1) * q))) :
    step ((10 ^ h - 1) * q) = 10 ^ (2 * h) - 1 := by
  have hr := ((step_repunit_mul_palindrome_iff h h q hh (by omega) hlo hhi).mp hpal).2
  rw [step_repunit_mul h h q hh (by omega) hlo hhi, hr]
  have hf : q + 1 + (10 ^ h - q) = 10 ^ h + 1 := by omega
  rw [hf]
  have hp : 0 < 10 ^ h := Nat.pow_pos (by decide)
  have he : (10 ^ h - 1) * (10 ^ h + 1) + (10 ^ h + 1) =
      10 ^ h * 10 ^ h + 10 ^ h := by
    calc
      _ = (10 ^ h - 1 + 1) * (10 ^ h + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 10 ^ h * (10 ^ h + 1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 10 ^ h)]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have hp2 : 10 ^ (2 * h) = 10 ^ h * 10 ^ h := by
    rw [show 2 * h = h + h by omega, Nat.pow_add]
  rw [hp2]
  omega

end X07GuardBridge

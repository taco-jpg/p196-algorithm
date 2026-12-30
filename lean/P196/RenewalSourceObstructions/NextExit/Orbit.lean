import P196.RenewalSourceObstructions.NextExit.Quotients
import P196.RenewalSourceObstructions.SourceRigidity.Main

/-! Ordinary-integer consequences of the exact next guarded quotient chain. -/

namespace PaperX07NextExit

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass Lychrel196

def seed (n : Nat) : Nat := (10 ^ (n + 4) - 1) * initial n

def lastInput (n : Nat) : Nat := (10 ^ (n + 4) - 1) * param n 8

theorem last_quotient_value (n : Nat) : param n 8 = 88 * scale n + 22 := by
  have hp := param_balance n 8
  omega

/-- This is the mirror difference of the actual last guarded input, not an independent scalar. -/
theorem next_exit_difference (n : Nat) :
    let A := 10 ^ (n + 4) - param n 8
    A < paddedReverse (n + 4) A ∧
    paddedReverse (n + 4) A - A = 76 * scale n - 67 ∧
    (paddedReverse (n + 4) A - A) % 10 = 3 := by
  dsimp only
  have hs := scale_ge n
  have hb := param_bounds n 8 (by decide) (by decide)
  have hp := last_quotient_value n
  have ha : (10 ^ (n + 4) - param n 8) + 22 = 12 * scale n := by
    rw [threshold]
    omega
  have hr := complement_reverse_balance n 8 (by decide) (by decide)
  have hm := congrArg (fun x => 88 * x)
    (Nat.sub_add_cancel (show 1 ≤ scale n by omega))
  simp only [Nat.mul_add, Nat.mul_one] at hm
  have hd : paddedReverse (n + 4) (10 ^ (n + 4) - param n 8) -
      (10 ^ (n + 4) - param n 8) + 67 = 76 * scale n := by omega
  have hu : scale n % 10 = 0 := by
    rw [scale_split, Nat.mul_mod]
    simp
  exact ⟨by omega, by omega, by omega⟩

theorem last_quotient_exit (n : Nat) :
    10 ^ (n + 4) ≤ quotientStep (param n 8) := by
  rw [param_step n 8 (by decide) (by decide), exit_value, threshold]
  have hs := scale_ge n
  omega

theorem next_exit_nonpal (n : Nat) : ¬ Palindrome (step (lastInput n)) := by
  have hb := param_bounds n 8 (by decide) (by decide)
  have hlo : 10 ^ (n + 4 - 1) < param n 8 := by
    rw [show n + 4 - 1 = n + 3 by omega, leading_threshold]
    exact hb.1
  have hhi : param n 8 < 10 ^ (n + 4) := (param_guard n 8 (by decide) (by decide)).2.1
  have hl := full_decimal_length (n + 4) (param n 8) (by omega) hlo hhi
  have he := last_quotient_exit n
  rw [quotientStep, hl] at he
  exact (nonpal_exit_iff (n + 4) (param n 8) (by omega) hlo hhi he).mpr
    (next_exit_difference n).1

theorem ordinary_quotient_eq (n j : Nat) (hj : j ≤ 5) :
    orbit (seed n) j = (10 ^ (n + 4) - 1) * quotientOrbit (initial n) j := by
  apply guarded_orbit_eq
  intro i hi
  exact guarded_through_four n i (by omega)

theorem fourth_is_last_input (n : Nat) : orbit (seed n) 4 = lastInput n := by
  rw [ordinary_quotient_eq n 4 (by decide), (quotient_chain n).2.2.2.1]
  rfl

theorem fifth_exit_value (n : Nat) :
    orbit (seed n) 5 = (10 ^ (n + 4) - 1) * (176 * scale n - 66) := by
  rw [ordinary_quotient_eq n 5 (by decide), (quotient_chain n).2.2.2.2, exit_value]

theorem nonpal_through_exit (n j : Nat) (hj : j ≤ 5) :
    ¬ Palindrome (orbit (seed n) j) := by
  by_cases he : j = 5
  · subst j
    change ¬ Palindrome (step (orbit (seed n) 4))
    rw [fourth_is_last_input]
    exact next_exit_nonpal n
  · apply guarded_orbit_nonpal
    intro i hi
    exact guarded_through_four n i (by omega)

/-- At this next exit no larger guarded exponent can return after three additions. -/
theorem next_exit_no_three_return (n k Q : Nat)
    (hk : n + 4 < k) (hQ : Guarded k Q) :
    orbit (lastInput n) 3 ≠ (10 ^ k - 1) * Q := by
  intro hr
  have hd := three_addition_exit_digit (n + 4) (param n 8) k Q
    (param_guard n 8 (by decide) (by decide)) (last_quotient_exit n)
    (next_exit_nonpal n) hk hQ hr
  have he := (next_exit_difference n).2.2
  omega

end PaperX07NextExit

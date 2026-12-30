import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base
import P196.Foundations.LychrelDigitSums

/-! The existing base-generic renewal construction and the decimal guard
proofs use extensionally equal ordinary reversal and orbit definitions. -/

namespace PaperX07Predecessors

theorem reverseFuel_digit_list (fuel n acc : Nat) :
    Lychrel196.reverseFuel fuel n acc =
      Agent120.Neutral.val 10 (Agent120.Neutral.digitsAux 10 fuel n).reverse +
      10 ^ (Agent120.Neutral.digitsAux 10 fuel n).length * acc := by
  induction fuel generalizing n acc with
  | zero => simp [Lychrel196.reverseFuel, Agent120.Neutral.digitsAux]
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n
      simp [Lychrel196.reverseFuel, Agent120.Neutral.digitsAux]
    · rw [Lychrel196.reverseFuel, if_neg hn, Agent120.Neutral.digitsAux, if_neg hn, ih]
      simp only [List.reverse_cons, Agent120.Neutral.val_append, List.length_reverse,
        Agent120.Neutral.val_cons, Agent120.Neutral.val_nil, Nat.mul_zero, Nat.add_zero,
        List.length_cons, Nat.pow_succ, Nat.mul_add]
      ac_rfl

theorem decimal_reverse_eq (n : Nat) :
    Lychrel196.reverse10 n = Agent120.Neutral.revNat 10 n := by
  have h := reverseFuel_digit_list n n 0
  simpa only [Nat.mul_zero, Nat.add_zero] using h

theorem decimal_step_eq (n : Nat) : Lychrel196.step n = Agent120.Neutral.step 10 n := by
  unfold Lychrel196.step Agent120.Neutral.step
  rw [decimal_reverse_eq]

theorem decimal_orbit_eq (n t : Nat) :
    Lychrel196.orbit n t = Agent120.Neutral.orbit 10 n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Lychrel196.orbit, Agent120.Neutral.orbit, ih, decimal_step_eq]

end PaperX07Predecessors

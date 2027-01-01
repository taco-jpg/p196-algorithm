import P196.Foundations.LychrelDigitSums

/-!
Research draft: abstract cyclic-debt inequality and ordinary-clock safety.
The residue aggregation/rotation identities and their numeric bridge are
proved on paper in README.md, not discharged by this module.
No local Lean executable was available; compilation and kernel replay pending.
-/

namespace RepunitReembeddingDebtDraft

open Lychrel196 DecimalMass

theorem local_debt_bound (a u v : Nat)
    (h : 11 * a + u = 18 + 10 * v) :
    7 ≤ u + v := by
  omega

theorem wordSum_lower_seven (w : Nat → Nat) (r : Nat)
    (h : ∀ i, i < r → 7 ≤ w i) :
    7 * r ≤ wordSum w r := by
  induction r with
  | zero => simp [wordSum]
  | succ r ih =>
    have hs := ih (fun i hi => h i (by omega))
    have hlast := h r (by omega)
    simp only [wordSum]
    omega

/-- u,v are the two predecessor debts and two current debts respectively.
The permutation accounting is retained as an explicit premise. -/
theorem cyclic_overflow_debt_bound (r d : Nat)
    (a u v : Nat → Nat)
    (h : ∀ i, i < r → 11 * a i + u i = 18 + 10 * v i)
    (hsum : wordSum (fun i => u i + v i) r = 4 * d) :
    7 * r ≤ 4 * d := by
  have hb := wordSum_lower_seven (fun i => u i + v i) r
    (fun i hi => local_debt_bound (a i) (u i) (v i) (h i hi))
  rw [hsum] at hb
  exact hb

/-- Ordinary numerical carry accounting plus exclusion of the two
necessary palindrome ratios. No surrogate dynamics is used. -/
theorem safe_step_of_budget (m r d C : Nat)
    (hm : digitSum m = 9 * (r + d))
    (hb : digitSum (step m) + 9 * C = 18 * (r + d))
    (hC : 0 < C)
    (hex : 11 * C ≠ 18 * (r + d)) :
    ¬ Palindrome (step m) := by
  intro hp
  rcases palindrome_step_digitSum_all m hp with h | h
  · omega
  · apply hex
    omega

/-- Same-next aliases with arbitrary changing widths preserve the exact
physical next, not necessarily the digit sum of the current row. -/
theorem equal_next_mass_balance (n m B C : Nat)
    (ha : step n = step m)
    (hn : digitSum (step n) + 9 * B = 2 * digitSum n)
    (hm : digitSum (step m) + 9 * C = 2 * digitSum m) :
    2 * digitSum m + 9 * B = 2 * digitSum n + 9 * C := by
  rw [ha] at hn
  omega

/-- A conditional all-time consumer of a supplied sequence of genuine
same-next representatives and their exact ordinary carry budgets. -/
theorem alias_chain_safe (n : Nat) (m r d C : Nat → Nat)
    (ha : ∀ t, step (m t) = step (orbit n t))
    (hm : ∀ t, digitSum (m t) = 9 * (r t + d t))
    (hb : ∀ t, digitSum (step (m t)) + 9 * C t = 18 * (r t + d t))
    (hC : ∀ t, 0 < C t)
    (hex : ∀ t, 11 * C t ≠ 18 * (r t + d t)) :
    IsLychrel (step n) := by
  intro k
  rw [orbit_from_step]
  change ¬ Palindrome (step (orbit n k))
  rw [← ha k]
  exact safe_step_of_budget (m k) (r k) (d k) (C k)
    (hm k) (hb k) (hC k) (hex k)

/-- Zero-debt consumer, with the actual one-clock carry bound supplied.
The paper proves this bound for saturated repunit representatives. -/
theorem saturated_alias_chain_safe (n : Nat) (m r C : Nat → Nat)
    (ha : ∀ t, step (m t) = step (orbit n t))
    (hm : ∀ t, digitSum (m t) = 9 * r t)
    (hb : ∀ t, digitSum (step (m t)) + 9 * C t = 18 * r t)
    (hC : ∀ t, 0 < C t ∧ C t ≤ r t) :
    IsLychrel (step n) := by
  apply alias_chain_safe n m r (fun _ => 0) C ha
  · intro t
    simpa using hm t
  · intro t
    simpa using hb t
  · intro t
    exact (hC t).1
  · intro t
    have hp := (hC t).1
    have hle := (hC t).2
    simp only [Nat.add_zero]
    omega

#print axioms cyclic_overflow_debt_bound
#print axioms safe_step_of_budget
#print axioms equal_next_mass_balance
#print axioms alias_chain_safe
#print axioms saturated_alias_chain_safe

end RepunitReembeddingDebtDraft

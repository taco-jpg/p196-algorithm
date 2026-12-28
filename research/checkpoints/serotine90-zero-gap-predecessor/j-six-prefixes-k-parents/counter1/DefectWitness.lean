import Std

/-! Source-only defect witness for the omitted bound in the first J-to-K draft. -/
namespace P196.Direct196Nongrowth.JSixPrefixesNongrowingKParentsDefect

theorem missing_digit_bound_witness :
    (0 : Nat) ≤ 1 ∧ (2 : Nat) = (19 + 1) / 10 ∧
      (1 : Nat) = (19 + 0) / 10 ∧
      (9 : Nat) + 10 * (2 + 1) = 2 * 19 + 1 + 0 ∧
      ¬ ((19 : Nat) = 14 ∧ (2 : Nat) = 1 ∧ (0 : Nat) = 0) := by
  decide

theorem missing_digit_bound_universal_statement_false :
    ¬ (∀ x c b : Nat, b ≤ 1 → c = (x + 1) / 10 →
      1 = (x + b) / 10 →
      9 + 10 * (c + 1) = 2 * x + 1 + b →
      x = 14 ∧ c = 1 ∧ b = 0) := by
  intro h
  have hBad := h 19 2 0 (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ ((19 : Nat) = 14)) hBad.1

#print axioms missing_digit_bound_witness
#print axioms missing_digit_bound_universal_statement_false
end P196.Direct196Nongrowth.JSixPrefixesNongrowingKParentsDefect

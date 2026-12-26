import P196.Actual196Finite129
import P196.Direct196Nongrowth.FirstHitReduction
import P196.Actual196LateOverflowBFrontier

/-! Combine the existing exact first-hit interface with the new A-family
exclusions. The original no-overflow and B11 alternatives remain explicit.
No branch exclusion or all-time verdict is supplied by this interface. -/
namespace Actual196LateFirstHit

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.FirstHitReduction

set_option autoImplicit false
set_option Elab.async false

/-- Exhaustive remaining cases for the same late canonical first-hit row.
The B predicate is the existing exact same-predecessor definition. -/
theorem late_first_hit_has_B_or_nooverflow (t L : Nat) (d : Nat → Nat)
    (ht : 129 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (DecimalDigits.carry (columnSum d L) L = 0 ∧
      ∀ i, i < L → columnSum d L i ≤ 9) ∨
    (DecimalDigits.carry (columnSum d L) L = 1 ∧ RemainingB t L d) := by
  rcases first_hit_final_cases t L d (by omega) hcan hfirst hpal with
      hzero | hone
  · exact Or.inl hzero
  · refine Or.inr ⟨hone.1, ?_⟩
    exact Actual196LateOverflowBFrontier.late_overflow_first_hit_has_B11
      t L d ht hcan hone.1 hpal hfirst

/-- Failure of decimal196 is equivalent to one of these complete actual
first-hit records at source time at least129. Earlier times are covered by
the imported finite110 theorem plus the new nineteen-state tail. -/
theorem not_conjecture_iff_late_B_or_nooverflow :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        129 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t + 1)) ∧
        ((DecimalDigits.carry (columnSum d L) L = 0 ∧
          ∀ i, i < L → columnSum d L i ≤ 9) ∨
         (DecimalDigits.carry (columnSum d L) L = 1 ∧ RemainingB t L d)) := by
  classical
  constructor
  · intro hnot
    obtain ⟨t, L, d, _, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    have ht : 129 ≤ t := by
      apply Classical.byContradiction
      intro h
      exact Actual196Finite129.no_palindrome_through_129
        (t + 1) (by omega) hpal
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      late_first_hit_has_B_or_nooverflow t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, _, _, _, hpal, _⟩ hconjecture
    exact hconjecture (t + 1) hpal

#print axioms late_first_hit_has_B_or_nooverflow
#print axioms not_conjecture_iff_late_B_or_nooverflow
end Actual196LateFirstHit

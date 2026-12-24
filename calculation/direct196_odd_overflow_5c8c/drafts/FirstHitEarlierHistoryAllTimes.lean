import P196.Direct196Overflow.FirstHitEarlierHistory
import P196.Direct196Overflow.Finite110

namespace Direct196Overflow.FirstHitEarlierHistory
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

/-- Existing finite110 acceptance supplies the clock; no finite row is
recomputed in this consumer. The first-hit and overflow premises are kept. -/
theorem actual_first_hit_overflow_earlier_history_all_times
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    EarlierFrontier t L d := by
  have ht : 110 ≤ t := by
    by_cases h : 110 ≤ t
    · exact h
    · exact False.elim
        (Finite110.no_palindrome_through_110 (t + 1) (by omega) hpal)
  exact actual_first_hit_overflow_earlier_history t L d ht hcan hc hfirst hpal


#print axioms actual_first_hit_overflow_earlier_history_all_times
end Direct196Overflow.FirstHitEarlierHistory

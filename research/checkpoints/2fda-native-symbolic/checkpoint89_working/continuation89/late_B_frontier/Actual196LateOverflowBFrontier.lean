import P196.Actual196LateOverflowFirstHitFrontier
import P196.Actual196A11Exclusion

/-!
Combine the late positive nonfull A0 exclusion with the A11 exclusion.
The accepted full-A first-hit exclusion is reused by the residual frontier.
Every surviving B witness remains the same canonical ordinary predecessor.
No B impossibility or no-overflow exclusion is asserted here.
-/

namespace Actual196LateOverflowBFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

/-- A late actual overflowing first hit must belong to the retained B11
family, with its exact physical width alternatives and actual predecessor. -/
theorem late_overflow_first_hit_has_B11 (t L : Nat) (d : Nat → Nat)
    (ht : 129 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t+1)))
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    ∃ m, 4 ≤ m ∧ m+4 ≤ L ∧
      wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t-1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m ∧
        ((L=m+4 ∧ m%2=0) ∨ 2*m+8 ≤ L) := by
  rcases Actual196LateOverflowFirstHitFrontier.late_overflow_first_hit_residual
    t L d ht hcan hc hpal hfirst with hA | hB
  · obtain ⟨m,hm,hwide,hprefix,_⟩ := hA
    exact False.elim
      (Actual196A11Exclusion.actual_A11_long_gap_impossible t L m d
        (by omega) hm hwide hcan hprefix)
  · exact hB

#print axioms late_overflow_first_hit_has_B11
end Actual196LateOverflowBFrontier

import P196.Agent1PeriodicEighteenReturn.RunAncestry

/-!
INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

A nine-high prefix of one complete admissible source forces its first
actual overflow. Reflection identifies the coefficient at `L-2`; the
original carry recurrence then determines both final physical carries.
No overflow premise or independently chosen carry is supplied.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry

set_option Elab.async false

theorem nine_high_prefix_forces_overflow (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hhead : q 0 = 9) (hone : 10 ≤ q 1) :
    3 ≤ L ∧ carry q L = 1 := by
  have hbound := ha.2.2.1 1 (by omega)
  have hreflect := ha.2.2.2.1 1 (by omega)
  rw [show L - 1 - 1 = L - 2 by omega] at hreflect
  have hwide : 3 ≤ L := by
    by_cases he : L = 2
    · rw [show L - 2 = 0 by omega, hhead] at hreflect
      omega
    · omega
  have hinnerBit := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hnearTop := carry_pred q (L - 1) (by omega)
  rw [show L - 1 - 1 = L - 2 by omega, ← hreflect] at hnearTop
  have hnearTopOne : carry q (L - 1) = 1 := by omega
  have hterminal := carry_top q L ha
  rw [hhead, hnearTopOne] at hterminal
  exact ⟨hwide, hterminal⟩

#print axioms nine_high_prefix_forces_overflow

end Direct196Nongrowth

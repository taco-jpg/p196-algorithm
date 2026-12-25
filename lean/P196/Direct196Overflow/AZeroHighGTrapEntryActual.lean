import P196.Direct196Overflow.AZeroHighGTrapEntry
import P196.Direct196Overflow.AZeroActualDualTrap

/-! The one-column entry enters an already accepted physical high trap.
The remaining half-width and same-map hypotheses are explicit. -/
namespace Direct196Overflow.AZeroHighGTrapEntryActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroHighGTrapEntry
set_option autoImplicit false
set_option Elab.async false

theorem physical_delay_two_binary_tail_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 6 ≤ r → r < 11 → j < W r)
    (hwidth : W 6 ≤ W 7)
    (hremain : 2*(j+1) ≤ W 6)
    (hH : (actualState (W 6) (q 6) j).overflow = 1 ∧
      (actualState (W 6) (q 6) j).low = 0 ∧
      (actualState (W 6) (q 6) j).delay.toNat =
        2+(actualState (W 6) (q 6) j).high)
    (hG : (actualState (W 7) (q 7) j).overflow = 0 ∧
      (actualState (W 7) (q 7) j).low = 0 ∧
      (actualState (W 7) (q 7) j).high = 1)
    (hF : (actualState (W 8) (q 8) j).overflow = 1 ∧
      (actualState (W 8) (q 8) j).low = 1 ∧
      (actualState (W 8) (q 8) j).delay.toNat =
        4+(actualState (W 8) (q 8) j).high)
    (hE : (actualState (W 9) (q 9) j).overflow = 0 ∧
      (actualState (W 9) (q 9) j).low = 0 ∧
      (actualState (W 9) (q 9) j).high = 1)
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  let s : Nat → State := fun r => actualState (W (r+6)) (q (r+6)) j
  let t : Nat → State := fun r => actualState (W (r+6)) (q (r+6)) (j+1)
  let a : Nat → Nat := fun r => q (r+6) j
  have ht : ∀ r, r < 4 → Transition (s r) (a r) (t r) := by
    intro r hr
    exact actual_transition_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) j (hfit (r+6) (by omega) (by omega))
  have he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr
    exact (actual_emit_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) j (hfit (r+6) (by omega) (by omega))).trans
        (hcols (r+6) (by omega) j
          (hfit ((r+6)+1) (by omega) (by omega))).symm
  have htrap := delay_two_column_forces_high_trap s t a ht he hH hG hF hE hb
  exact Direct196Overflow.AZeroActualDualTrap.physical_successor_avoids_high_trap
    (q 6) (q 7) (W 6) (W 7) (j+1)
    (ha 6 (by decide)) (ha 7 (by decide)) hwidth hremain
    (by intro i hi; exact (hcols 6 (by decide) i (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidth)).symm) htrap

#print axioms physical_delay_two_binary_tail_impossible
end Direct196Overflow.AZeroHighGTrapEntryActual

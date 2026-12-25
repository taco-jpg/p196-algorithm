import P196.Direct196Overflow.AZeroFullColumns

/-!
A physical cut at or before the shortest row's half-width still has a
literal original next column in every participating complete row.
Consequently a local no-next-column obstruction cannot be kept merely
because the finite half-path has ended. The complete physical maps are
essential; this does not alter the original folded Accepts predicate.
-/
namespace Direct196Overflow.AZeroPhysicalHalfCut
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem physical_half_cut_has_column
    (n : Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (k : Nat)
    (hW : 2 ≤ W 0)
    (hmin : ∀ r, r < n → W 0 ≤ W r)
    (hcut : 2*k ≤ W 0)
    (ha : ∀ r, r < n → Admissible (W r) (q r))
    (hmap : ∀ r, r+1 < n →
      nextColumns (q r) (W r) k = q (r+1) k) :
    ∃ (t : Nat → State) (a : Nat → Nat),
      (∀ r, r < n →
        Transition (actualState (W r) (q r) k) (a r) (t r)) ∧
      (∀ r, r+1 < n →
        emit (actualState (W r) (q r) k) (a r) (t r).high = a (r+1)) := by
  have hfit (r : Nat) (hr : r < n) : k < W r := by
    have hw := hmin r hr
    omega
  refine ⟨fun r => actualState (W r) (q r) (k+1), fun r => q r k, ?_, ?_⟩
  · intro r hr
    exact AZeroFullColumns.actual_transition_full
      (W r) (q r) (ha r hr) k (hfit r hr)
  · intro r hr
    exact (AZeroFullColumns.actual_emit_full
      (W r) (q r) (ha r (by omega)) k (hfit r (by omega))).trans (hmap r hr)

#print axioms physical_half_cut_has_column
end Direct196Overflow.AZeroPhysicalHalfCut

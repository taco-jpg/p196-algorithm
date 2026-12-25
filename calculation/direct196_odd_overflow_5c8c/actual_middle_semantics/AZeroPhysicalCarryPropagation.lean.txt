import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.AZeroHighCarryPropagation

/-!
The generalized carry restrictions on the SAME seven complete physical rows.
All actual transitions use j and j+1 with an explicit j < W r guard.
No independent row, cached edge, or physical centre is substituted.
-/
namespace Direct196Overflow.AZeroPhysicalCarryPropagation
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem physical_small_delay_zero_high
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 7 → Admissible (W r) (q r))
    (hfit : ∀ r, r < 7 → j < W r)
    (hmap : ∀ r, r < 6 → nextColumns (q r) (W r) j = q (r+1) j)
    (hp : carry (q 0) (W 0) = 1 ∧
      (actualState (W 0) (q 0) j).delay.toNat ≤ 4)
    (hl : carry (q 1) (W 1) = 0 ∧ carry (q 1) j = 0 ∧
      carry (q 1) (W 1-j) = 1)
    (hk : carry (q 2) (W 2) = 0 ∧ carry (q 2) j = 1 ∧
      carry (q 2) (W 2-j) = 1)
    (hj : carry (q 3) (W 3) = 0 ∧ carry (q 3) j = 0)
    (hi : carry (q 4) (W 4) = 0 ∧ carry (q 4) j = 1) :
    carry (q 3) (W 3-j) = 0 ∧ carry (q 4) (W 4-j) = 0 ∧
      carry (q 5) (W 5-j) = 0 := by
  apply AZeroHighCarryPropagation.small_delay_zero_high
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => q r j)
  · intro r hr
    exact AZeroFullColumns.actual_transition_full (W r) (q r)
      (ha r hr) j (hfit r hr)
  · intro r hr
    exact (AZeroFullColumns.actual_emit_full (W r) (q r)
      (ha r (by omega)) j (hfit r (by omega))).trans (hmap r hr)
  · exact hp
  · exact hl
  · exact hk
  · exact hj
  · exact hi

theorem physical_generalized_delay_lower
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 7 → Admissible (W r) (q r))
    (hfit : ∀ r, r < 7 → j < W r)
    (hmap : ∀ r, r < 6 → nextColumns (q r) (W r) j = q (r+1) j)
    (hp : carry (q 0) (W 0) = 1 ∧
      (actualState (W 0) (q 0) j).delay.toNat ≤ 4)
    (hl : carry (q 1) (W 1) = 0 ∧ carry (q 1) j = 0 ∧
      carry (q 1) (W 1-j) = 1)
    (hk : carry (q 2) (W 2) = 0 ∧ carry (q 2) j = 1 ∧
      carry (q 2) (W 2-j) = 1)
    (hj : carry (q 3) (W 3) = 0 ∧ carry (q 3) j = 0)
    (hi : carry (q 4) (W 4) = 0 ∧ carry (q 4) j = 1)
    (hh : carry (q 5) (W 5) = 1)
    (hg : carry (q 6) (W 6-j) = 1) :
    5 ≤ carry (q 5) j + (actualState (W 5) (q 5) j).delay.toNat := by
  apply AZeroHighCarryPropagation.coupled_delay_lower
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => q r j)
  · intro r hr
    exact AZeroFullColumns.actual_transition_full (W r) (q r)
      (ha r hr) j (hfit r hr)
  · intro r hr
    exact (AZeroFullColumns.actual_emit_full (W r) (q r)
      (ha r (by omega)) j (hfit r (by omega))).trans (hmap r hr)
  · exact hp
  · exact hl
  · exact hk
  · exact hj
  · exact hi
  · exact hh
  · exact hg

#print axioms physical_small_delay_zero_high
#print axioms physical_generalized_delay_lower
end Direct196Overflow.AZeroPhysicalCarryPropagation

import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.AZeroThreeRowDelay
import P196.Direct196Overflow.AZeroHighCarryStrip

/-!
Lift the local three-row and seven-row inequalities to the SAME complete
physical coefficient functions. All queried columns satisfy j < W r.
The transition and emission facts are the original actualState identities.
No saved graph membership or independently selected row is substituted.
-/
namespace Direct196Overflow.AZeroPhysicalCarryDelays
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

/-- Three original physical rows satisfy the delay bound at every
position where the three physical columns exist. -/
theorem physical_three_row_delay_lower
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 3 → Admissible (W r) (q r))
    (hfit : ∀ r, r < 3 → j < W r)
    (hmap : ∀ r, r < 2 → nextColumns (q r) (W r) j = q (r+1) j)
    (hpg : carry (q 0) (W 0) = 1)
    (hlg : carry (q 1) (W 1) = 0)
    (hll : carry (q 1) j = 1)
    (hlh : carry (q 1) (W 1-j) = 1)
    (hkh : carry (q 2) (W 2-j) = 1) :
    5 ≤ (actualState (W 0) (q 0) j).delay.toNat := by
  exact AZeroThreeRowDelay.source_delay_lower
    (actualState (W 0) (q 0) j)
    (actualState (W 1) (q 1) j)
    (actualState (W 2) (q 2) j)
    (actualState (W 0) (q 0) (j+1))
    (actualState (W 1) (q 1) (j+1))
    (actualState (W 2) (q 2) (j+1))
    (q 0 j) (q 1 j) (q 2 j)
    (AZeroFullColumns.actual_transition_full (W 0) (q 0)
      (ha 0 (by decide)) j (hfit 0 (by decide)))
    (AZeroFullColumns.actual_transition_full (W 1) (q 1)
      (ha 1 (by decide)) j (hfit 1 (by decide)))
    (AZeroFullColumns.actual_transition_full (W 2) (q 2)
      (ha 2 (by decide)) j (hfit 2 (by decide)))
    ((AZeroFullColumns.actual_emit_full (W 0) (q 0)
      (ha 0 (by decide)) j (hfit 0 (by decide))).trans
        (by simpa only [Nat.reduceAdd] using hmap 0 (by decide)))
    ((AZeroFullColumns.actual_emit_full (W 1) (q 1)
      (ha 1 (by decide)) j (hfit 1 (by decide))).trans
        (by simpa only [Nat.reduceAdd] using hmap 1 (by decide)))
    hpg hlg hll hlh hkh

/-- Seven original physical rows retain the exact P,L,K,J,I,H,G carry
conditions. The required further column is explicit in hfit. -/
theorem physical_seven_row_delay_lower
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 7 → Admissible (W r) (q r))
    (hfit : ∀ r, r < 7 → j < W r)
    (hmap : ∀ r, r < 6 → nextColumns (q r) (W r) j = q (r+1) j)
    (hp : carry (q 0) (W 0) = 1 ∧
      (actualState (W 0) (q 0) j).delay.toNat = 0)
    (hl : carry (q 1) (W 1) = 0 ∧ carry (q 1) j = 0 ∧
      carry (q 1) (W 1-j) = 1)
    (hk : carry (q 2) (W 2) = 0 ∧ carry (q 2) j = 1 ∧
      carry (q 2) (W 2-j) = 1)
    (hj : carry (q 3) (W 3) = 0 ∧ carry (q 3) j = 0)
    (hi : carry (q 4) (W 4) = 0 ∧ carry (q 4) j = 1)
    (hh : carry (q 5) (W 5) = 1)
    (hg : carry (q 6) (W 6-j) = 1) :
    5 ≤ carry (q 5) j + (actualState (W 5) (q 5) j).delay.toNat := by
  apply AZeroHighCarryStrip.coupled_delay_lower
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

#print axioms physical_three_row_delay_lower
#print axioms physical_seven_row_delay_lower
end Direct196Overflow.AZeroPhysicalCarryDelays

import P196.Direct196Overflow.AZeroBinaryThirteen
import P196.Direct196Overflow.AZeroFullColumns

/-!
The exact binary-thirteen obstruction on the same eleven complete rows.
Every original transition is instantiated at the same physical column j;
all ten complete successor maps and all eleven column bounds are retained.
-/
namespace Direct196Overflow.AZeroBinaryThirteenActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroBinaryThirteen
set_option autoImplicit false
set_option Elab.async false

theorem physical_root_delay_binary_thirteen_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, r < 11 → j < W r)
    (hR : (actualState (W 0) (q 0) j).overflow = 1) (hdelay : 5 ≤ (actualState (W 0) (q 0) j).delay.toNat)
    (hP : (actualState (W 1) (q 1) j).overflow = 1 ∧ (actualState (W 1) (q 1) j).low = 0 ∧
      (actualState (W 1) (q 1) j).high = 0 ∧ (actualState (W 1) (q 1) j).delay.toNat = 9)
    (hL : (actualState (W 2) (q 2) j).overflow = 0 ∧ (actualState (W 2) (q 2) j).low = 1 ∧ (actualState (W 2) (q 2) j).high = 1)
    (hK : (actualState (W 3) (q 3) j).overflow = 0 ∧ (actualState (W 3) (q 3) j).low = 1 ∧ (actualState (W 3) (q 3) j).high = 0)
    (hJ : (actualState (W 4) (q 4) j).overflow = 0 ∧ (actualState (W 4) (q 4) j).low = 0 ∧ (actualState (W 4) (q 4) j).high = 1)
    (hI : (actualState (W 5) (q 5) j).overflow = 0 ∧ (actualState (W 5) (q 5) j).low = 1 ∧ (actualState (W 5) (q 5) j).high = 1)
    (hH : (actualState (W 6) (q 6) j).overflow = 1 ∧ (actualState (W 6) (q 6) j).low = 1 ∧
      (actualState (W 6) (q 6) j).delay.toNat = 8+(actualState (W 6) (q 6) j).high)
    (hG : (actualState (W 7) (q 7) j).overflow = 0 ∧ (actualState (W 7) (q 7) j).low = 1 ∧ (actualState (W 7) (q 7) j).high = 1)
    (hF : (actualState (W 8) (q 8) j).overflow = 1 ∧ (actualState (W 8) (q 8) j).low = 1 ∧
      (actualState (W 8) (q 8) j).high = 1 ∧ (actualState (W 8) (q 8) j).delay.toNat = 0)
    (hE : (actualState (W 9) (q 9) j).overflow = 0 ∧ (actualState (W 9) (q 9) j).low = 0 ∧ (actualState (W 9) (q 9) j).high = 0)
    (hbinary : q 10 j = 0 ∨ q 10 j = 11) : False := by
  let s : Nat → State := fun r => actualState (W r) (q r) j
  let t : Nat → State := fun r => actualState (W r) (q r) (j+1)
  let a : Nat → Nat := fun r => q r j
  have ht : ∀ r, r < 10 → Transition (s r) (a r) (t r) := by
    intro r hr
    exact actual_transition_full (W r) (q r) (ha r (by omega))
      j (hfit r (by omega))
  have he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr
    exact (actual_emit_full (W r) (q r) (ha r (by omega))
      j (hfit r (by omega))).trans
        (hcols r hr j (hfit (r+1) (by omega))).symm
  exact root_delay_binary_thirteen_impossible s t a ht he
    hR hdelay hP hL hK hJ hI hH hG hF hE hbinary

#print axioms physical_root_delay_binary_thirteen_impossible
end Direct196Overflow.AZeroBinaryThirteenActual

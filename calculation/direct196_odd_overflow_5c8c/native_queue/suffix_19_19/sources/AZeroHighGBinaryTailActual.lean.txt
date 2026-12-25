import P196.Direct196Overflow.AZeroHighGBinaryTail
import P196.Direct196Overflow.AZeroFullColumns

/-!
The H/G/F/E obstruction on one column of the same eleven complete rows.
Rows0..10 are R,P,L,K,J,I,H,G,F,E,D. Every adjacent full map is retained;
only the physical columns6..10 are needed for this local contradiction.
-/
namespace Direct196Overflow.AZeroHighGBinaryTailActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroHighGBinaryTail
set_option autoImplicit false
set_option Elab.async false

theorem physical_small_delay_binary_tail_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 6 ≤ r → r < 11 → j < W r)
    (hH : (actualState (W 6) (q 6) j).overflow = 1)
    (hdelay : (actualState (W 6) (q 6) j).delay.toNat ≤ 2)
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
    (hbinary : q 10 j = 0 ∨ q 10 j = 11) : False := by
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
  exact small_delay_binary_tail_impossible s t a ht he
    hH hdelay hG hF hE hbinary

#print axioms physical_small_delay_binary_tail_impossible
end Direct196Overflow.AZeroHighGBinaryTailActual

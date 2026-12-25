import P196.Direct196Overflow.AZeroLowFBinaryTail
import P196.Direct196Overflow.AZeroFullColumns

/-!
The G/F/E contradiction on the same eleven complete actual rows.
Rows0..10 are R,P,L,K,J,I,H,G,F,E,D. All ten complete maps are
retained; the local physical column only needs rows7..10.
-/
namespace Direct196Overflow.AZeroLowFBinaryTailActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowFBinaryTail
set_option autoImplicit false
set_option Elab.async false

theorem physical_low_F_binary_tail_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 7 ≤ r → r < 11 → j < W r)
    (hG : (actualState (W 7) (q 7) j).overflow = 0 ∧
      (actualState (W 7) (q 7) j).low = 1 ∧
      (actualState (W 7) (q 7) j).high = 0)
    (hF : (actualState (W 8) (q 8) j).overflow = 1 ∧
      (actualState (W 8) (q 8) j).low = 0 ∧
      (actualState (W 8) (q 8) j).delay.toNat =
        5+(actualState (W 8) (q 8) j).high)
    (hE : (actualState (W 9) (q 9) j).overflow = 0 ∧
      (actualState (W 9) (q 9) j).low = 1 ∧
      (actualState (W 9) (q 9) j).high = 0)
    (hbinary : q 10 j = 0 ∨ q 10 j = 11) : False := by
  let s : Nat → State := fun r => actualState (W (r+7)) (q (r+7)) j
  let t : Nat → State := fun r => actualState (W (r+7)) (q (r+7)) (j+1)
  let a : Nat → Nat := fun r => q (r+7) j
  have ht : ∀ r, r < 3 → Transition (s r) (a r) (t r) := by
    intro r hr
    exact actual_transition_full (W (r+7)) (q (r+7))
      (ha (r+7) (by omega)) j (hfit (r+7) (by omega) (by omega))
  have he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr
    exact (actual_emit_full (W (r+7)) (q (r+7))
      (ha (r+7) (by omega)) j (hfit (r+7) (by omega) (by omega))).trans
        (hcols (r+7) (by omega) j
          (hfit ((r+7)+1) (by omega) (by omega))).symm
  exact low_F_binary_tail_impossible s t a ht he hG hF hE hbinary

#print axioms physical_low_F_binary_tail_impossible
end Direct196Overflow.AZeroLowFBinaryTailActual

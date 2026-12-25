import P196.Direct196Overflow.AZeroLowHUpperFour

/-!
The two-column UpperOne/G4 continuation is instantiated on the same
eleven admissible rows and ten complete maps. The next binary column
eliminates only the low-I reset. No folded-centre room is assumed.
-/
namespace Direct196Overflow.AZeroLowHUpperFourActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowHDoubleNine
open Direct196Overflow.AZeroLowHUpperFour
set_option autoImplicit false
set_option Elab.async false

theorem physical_upper_one_four_continuation
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (hp : UpperOne (fun r => actualState (W (r+1)) (q (r+1)) j))
    (hg : q 7 j = 4)
    (hb : q 10 j = 0 ∨ q 10 j = 11)
    (hbn : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11) :
    q 1 j = 6+9*(actualState (W 1) (q 1) j).high ∧
    q 2 j = 15 ∧ q 3 j = 12 ∧ q 4 j = 4 ∧ q 5 j = 9 ∧ q 6 j = 9 ∧
    q 7 j = 4 ∧ q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0 ∧
    HighIReset (fun r => actualState (W r) (q r) (j+1)) := by
  apply upper_one_four_continuation
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1)) ?_ ?_ ?_ ?_ hp hg hb hbn
  · intro r hr hrl
    have hfit := hj r hr (by omega)
    exact actual_transition_full (W r) (q r) (ha r (by omega)) j (by omega)
  · intro r hr hrl
    have hfit := hj r hr (by omega)
    have htarget := hj (r+1) (by omega) (by omega)
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) j (by omega)).trans
      (hcols r hrl j (by omega)).symm
  · intro r hr hrl
    exact actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
      (hj r hr (by omega))
  · intro r hr hrl
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
      (hj r hr (by omega))).trans
      (hcols r hrl (j+1) (hj (r+1) (by omega) (by omega))).symm

#print axioms physical_upper_one_four_continuation
end Direct196Overflow.AZeroLowHUpperFourActual

import P196.Direct196Overflow.AZeroLowHDoubleNine

/-!
Two physical G9 columns share the same eleven rows and ten complete maps.
The generic upper alternatives are instantiated without a new centre,
orbit, or predecessor selection.
-/
namespace Direct196Overflow.AZeroLowHDoubleNineActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowHUpperNine
open Direct196Overflow.AZeroLowHDoubleNine
set_option autoImplicit false
set_option Elab.async false

theorem physical_fifth_two_nines_upper_cases
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (hp : FifthPorts (fun r => actualState (W (r+1)) (q (r+1)) j))
    (hg : ∀ c, c < 2 → q 7 (j+c) = 9)
    (hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11) :
    (actualState (W 6) (q 6) j).high = 1 ∧
      (UpperNine (fun r => actualState (W (r+1)) (q (r+1)) (j+2)) ∨
       UpperOne (fun r => actualState (W (r+1)) (q (r+1)) (j+2))) := by
  let s : Nat → Nat → State := fun c r =>
    actualState (W (r+1)) (q (r+1)) (j+c)
  let a : Nat → Nat → Nat := fun c r => q (r+1) (j+c)
  have ht : ∀ c, c < 2 → ∀ r, r < 9 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hfit := hj (r+1) (by omega) (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      actual_transition_full (W (r+1)) (q (r+1))
        (ha (r+1) (by omega)) (j+c) (by omega)
  have he : ∀ c, c < 2 → ∀ r, r < 9 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hfit := hj (r+1) (by omega) (by omega)
    have htarget := hj ((r+1)+1) (by omega) (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      (actual_emit_full (W (r+1)) (q (r+1))
        (ha (r+1) (by omega)) (j+c) (by omega)).trans
          (hcols (r+1) (by omega) (j+c) (by omega)).symm
  exact fifth_two_nines_upper_cases s a ht he hp hg hb

#print axioms physical_fifth_two_nines_upper_cases
end Direct196Overflow.AZeroLowHDoubleNineActual

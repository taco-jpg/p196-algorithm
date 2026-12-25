import P196.Direct196Overflow.AZeroLowHUpperNine

/-!
The upper balance9 step is instantiated on one physical P..E column.
All eleven rows and ten complete maps remain explicit. No folded-centre
restriction or occurrence on the ordinary196 orbit is inferred.
-/
namespace Direct196Overflow.AZeroLowHUpperNineActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowHUpperNine
set_option autoImplicit false
set_option Elab.async false

theorem physical_upper_balance_nine_forces_nine
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (hp : UpperNine (fun r => actualState (W (r+1)) (q (r+1)) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) :
    q 2 j = 9 ∧ q 3 j = 9 ∧ q 4 j = 18 ∧ q 5 j = 16 ∧ q 6 j = 14 ∧
      q 7 j = 9 ∧ q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0 ∧
      (actualState (W 6) (q 6) j).high = 1 ∧
      UpperZero (fun r => actualState (W (r+1)) (q (r+1)) (j+1)) := by
  let s : Nat → State := fun r => actualState (W (r+1)) (q (r+1)) j
  let t : Nat → State := fun r => actualState (W (r+1)) (q (r+1)) (j+1)
  let a : Nat → Nat := fun r => q (r+1) j
  have ht : ∀ r, r < 9 → Transition (s r) (a r) (t r) := by
    intro r hr
    exact actual_transition_full (W (r+1)) (q (r+1))
      (ha (r+1) (by omega)) j (hj (r+1) (by omega) (by omega))
  have he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr
    exact (actual_emit_full (W (r+1)) (q (r+1))
      (ha (r+1) (by omega)) j (hj (r+1) (by omega) (by omega))).trans
        (hcols (r+1) (by omega) j
          (hj ((r+1)+1) (by omega) (by omega))).symm
  exact upper_balance_nine_forces_nine s t a ht he hp hb

#print axioms physical_upper_balance_nine_forces_nine
end Direct196Overflow.AZeroLowHUpperNineActual

/- Additive physical transport through the next original G9 column. -/
namespace Direct196Overflow.AZeroLowHUpperNineActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowHUpperNine
set_option autoImplicit false
set_option Elab.async false

theorem physical_upper_zero_nine_transports
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (hp : UpperZero (fun r => actualState (W (r+1)) (q (r+1)) j))
    (hg : q 7 j = 9) (hb : q 10 j = 0 ∨ q 10 j = 11) :
    q 1 j = (actualState (W 6) (q 6) j).high+
      9*(actualState (W 1) (q 1) j).high ∧
    q 2 j = (actualState (W 6) (q 6) j).high ∧
    q 3 j = 2+(actualState (W 6) (q 6) j).high ∧
    q 4 j = 5+2*(actualState (W 6) (q 6) j).high ∧
    q 5 j = 11+5*(actualState (W 6) (q 6) j).high ∧
    q 6 j = 4+9*(actualState (W 6) (q 6) j).high ∧
    q 7 j = 9 ∧ q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0 ∧
    SmallUpper (actualState (W 6) (q 6) j).high
      (fun r => actualState (W (r+1)) (q (r+1)) (j+1)) := by
  apply upper_zero_nine_transports
    (fun r => actualState (W (r+1)) (q (r+1)) j)
    (fun r => actualState (W (r+1)) (q (r+1)) (j+1))
    (fun r => q (r+1) j) ?_ ?_ hp hg hb
  · intro r hr
    exact actual_transition_full (W (r+1)) (q (r+1))
      (ha (r+1) (by omega)) j (hj (r+1) (by omega) (by omega))
  · intro r hr
    exact (actual_emit_full (W (r+1)) (q (r+1))
      (ha (r+1) (by omega)) j (hj (r+1) (by omega) (by omega))).trans
      (hcols (r+1) (by omega) j (hj ((r+1)+1) (by omega) (by omega))).symm

#print axioms physical_upper_zero_nine_transports
end Direct196Overflow.AZeroLowHUpperNineActual

/- Additive exclusion of the eta0 arm at one original fitting column. -/
namespace Direct196Overflow.AZeroLowHUpperNineActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowHUpperNine
set_option autoImplicit false
set_option Elab.async false

theorem physical_small_upper_zero_binary_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (hp : SmallUpper 0 (fun r => actualState (W (r+1)) (q (r+1)) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  apply small_upper_zero_binary_impossible
    (fun r => actualState (W (r+1)) (q (r+1)) j)
    (fun r => actualState (W (r+1)) (q (r+1)) (j+1))
    (fun r => q (r+1) j) ?_ ?_ hp hb
  · intro r hr
    exact actual_transition_full (W (r+1)) (q (r+1))
      (ha (r+1) (by omega)) j (hj (r+1) (by omega) (by omega))
  · intro r hr
    exact (actual_emit_full (W (r+1)) (q (r+1))
      (ha (r+1) (by omega)) j (hj (r+1) (by omega) (by omega))).trans
      (hcols (r+1) (by omega) j (hj ((r+1)+1) (by omega) (by omega))).symm

#print axioms physical_small_upper_zero_binary_impossible
end Direct196Overflow.AZeroLowHUpperNineActual

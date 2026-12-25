import P196.PaperBandBudgets.Reset

/-! Odd output coefficients in an actual nongrowth image.
The prefix count records coefficient parity, without requiring one contiguous
odd interval. All carry ports are the original computed physical cuts. -/

set_option autoImplicit false
set_option Elab.async false

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns

/-- Number of odd coefficients in the literal prefix of length n. -/
def oddCoefficientCount (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => oddCoefficientCount q n + q n % 2

/-- A non9 output has equal reflected outgoing carries. Source9 remains
possible: its non9 outputs0 and18 require equal actual inlet bits. -/
private theorem outgoing_equal_of_nonnine_image
    (p : Nat → Nat) (L j : Nat)
    (hp : Admissible L p) (hng : carry p L = 0)
    (hj : j < L) (hn : nextColumns p L j ≠ 9) :
    carry p (j + 1) = carry p (L - j) := by
  by_cases hsource : p j = 9
  · have hleft := carry_bounded p L hp.2.2.1 j (by omega)
    have hright := carry_bounded p L hp.2.2.1 (L - 1 - j) (by omega)
    have hemit := folded_emission_no_overflow p L j hj hp.2.2.2.1 hng
    rw [hsource] at hemit
    have hin : carry p j = carry p (L - 1 - j) := by omega
    have hfold := folded_carry_transition p L j hj hp.2.2.2.1
    calc
      carry p (j + 1) = (p j + carry p j) / 10 := hfold.1
      _ = (p j + carry p (L - 1 - j)) / 10 := by rw [hin]
      _ = carry p (L - j) := hfold.2.symm
  · have hleft := carry_reset p L (p j) j hp hj rfl hsource
    have hsym := hp.2.2.2.1 j hj
    have hright := carry_reset p L (p j) (L - 1 - j) hp
      (by omega) hsym.symm hsource
    rw [show L - 1 - j + 1 = L - j by omega] at hright
    exact hleft.trans hright.symm

/-- The parity of the counted actual output prefix is exactly the parity
of its two physical boundary cuts. Only this output prefix must avoid9. -/
theorem nongrowth_odd_prefix_cut_parity
    (p : Nat → Nat) (L k : Nat)
    (hp : Admissible L p) (hng : carry p L = 0)
    (hk : k ≤ L)
    (hn : ∀ j, j < k → nextColumns p L j ≠ 9) :
    oddCoefficientCount (nextColumns p L) k % 2 =
      (carry p k + carry p (L - k)) % 2 := by
  revert hk hn
  induction k with
  | zero =>
    intro _ _
    change 0 = (carry p 0 + carry p L) % 2
    rw [hng]
    rfl
  | succ k ih =>
    intro hk hn
    have hkL : k < L := by omega
    have hprevious := ih (by omega) (by
      intro j hj
      exact hn j (by omega))
    have hout := outgoing_equal_of_nonnine_image p L k hp hng hkL
      (hn k (by omega))
    have hcolumn := next_column_no_overflow p L k hkL hp.2.2.2.1 hng
    change (oddCoefficientCount (nextColumns p L) k +
      nextColumns p L k % 2) % 2 =
        (carry p (k + 1) + carry p (L - (k + 1))) % 2
    rw [show L - (k + 1) = L - 1 - k by omega]
    omega

/-- At the midpoint of an even-width nongrowth image the two physical
cuts coincide. Therefore a non9 image has an even number of odd
coefficients in its first half, without any interval-shape premise. -/
theorem nongrowth_even_width_odd_count
    (p : Nat → Nat) (H : Nat)
    (hp : Admissible (2 * H) p) (hng : carry p (2 * H) = 0)
    (hn : ∀ j, j < 2 * H → nextColumns p (2 * H) j ≠ 9) :
    oddCoefficientCount (nextColumns p (2 * H)) H % 2 = 0 := by
  have hprefix := nongrowth_odd_prefix_cut_parity p (2 * H) H hp hng
    (by omega) (by
      intro j hj
      exact hn j (by omega))
  rw [show 2 * H - H = H by omega] at hprefix
  omega

#print axioms nongrowth_odd_prefix_cut_parity
#print axioms nongrowth_even_width_odd_count

end Direct196Nongrowth

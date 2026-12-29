import P196.Direct196Nongrowth.KFourUnitFourIncomingCore

/-! The genuine preceding row is produced from the actual clock.
No chosen-row hypothesis or width premise is added. SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourIncomingActual
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

theorem actual_clock_unit_four_predecessor
    (k W : Nat) (b : Nat → Nat) (hk : 0 < k)
    (hb : Canonical (orbit 196 k) b W)
    (h0 : columnSum b W 0 = 5) (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9) (hUnit : b 0 = 4) :
    ∃ (x : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k - 1)) x L ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      W = L + 1 ∧ 3 ≤ L ∧
    carry (columnSum x L) L = 1 ∧
    columnSum x L 0 = 14 ∧ columnSum x L 1 = 9 ∧ columnSum x L 2 = 9 ∧
    carry (columnSum x L) 1 = 1 ∧ carry (columnSum x L) 2 = 1 ∧
    carry (columnSum x L) 3 = 1 ∧
    carry (columnSum x L) (L - 1) = 0 ∧
    carry (columnSum x L) (L - 2) = 0 ∧
    carry (columnSum x L) (L - 3) = 0 ∧
    b (W - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (W - 2) = 4 ∧ b (W - 3) = 9 ∧ b (W - 4) = 9 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨x, L, hx⟩ := canonical_exists (orbit 196 j)
    (orbit_positive 196 (by decide) j)
  have hp := KFourUnitFourIncomingCore.unit_four_incoming_prefix
    (orbit 196 j) (orbit 196 (j + 1)) L W x b hx hb rfl h0 h1 h2 hUnit
  have hi : j + 1 - 1 = j := by omega
  refine ⟨x, L, ?_, ?_, hp⟩
  · simpa only [hi] using hx
  · simp only [hi, orbit]

/-- Explicit use of the original no-earlier-palindrome premise. -/
theorem original_previous_not_palindrome_after_three
    (t : Nat) (ht : 110 ≤ t)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) := by
  have hn := hfirst (t - 2) (by omega)
  have hi : t - 5 + 3 = t - 2 := by omega
  change ¬ Palindrome (orbit 196 (t - 5 + 3))
  simpa only [hi] using hn

#print axioms actual_clock_unit_four_predecessor
#print axioms original_previous_not_palindrome_after_three
end Direct196Nongrowth.KFourUnitFourIncomingActual

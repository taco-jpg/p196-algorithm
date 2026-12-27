import P196.Actual196AZeroFullEarlierPalindrome
import P196.Actual196AZeroPositiveGapExclusion

/-!
A positive A0 prefix in a late actual row must be the complete-width case
and forces an earlier palindrome. The width alternatives come from the
existing exact ordinary predecessor theorem. The existing nonfull
exclusion and the complete-width predecessor result are reused.
-/

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
  NormalizationBridge SevenColumnProjection Direct196Overflow

namespace Actual196AZeroCompletePrefix

/-- No width alternative, terminal carry, next-palindrome premise or
first-hit premise is supplied: the actual prefix forces the complete case
and the same canonical second predecessor at time t-2. -/
theorem actual_positive_A0_has_earlier_palindrome
    (t L m : Nat) (d : Nat → Nat)
    (ht : 129 ≤ t) (hm : 1 ≤ m) (hfit : m + 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0) :
    L = m + 6 ∧ ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (m + 5) ∧
      DecimalDigits.carry (columnSum f (m + 5)) (m + 5) = 1 ∧
      wordPrefix (columnSum f (m + 5)) (m + 5) =
        ZeroGapAFull.zeroFourteen m ∧
      Palindrome (orbit 196 (t - 2)) ∧
      orbit 196 (t - 1) = 154 * (10 ^ (m + 3) + 1) := by
  obtain ⟨_e,_he,_hcarry,_hsource,hwidth⟩ :=
    ZeroGap196Strong.previous_A_prefix t L m 0 d
      (by omega) hcan (Or.inl rfl) hfit hp
  rcases hwidth with ⟨hfull,_hb⟩ | ⟨_hb,hwide⟩ | ⟨hb,_hwide⟩
  · have hcanFull : Canonical (orbit 196 t) d (m + 6) := by
      simpa only [hfull] using hcan
    have hpFull : wordPrefix (columnSum d (m + 6)) (m + 5) =
        ZeroGapA.target m 0 := by
      simpa only [hfull] using hp
    exact ⟨hfull,
      Actual196AZeroFullEarlierPalindrome.actual_full_A0_zero_predecessor
        t m d (by omega) hm hcanFull hpFull⟩
  · exact False.elim
      (Actual196AZeroPositiveGapExclusion.actual_A0_positive_gap_impossible
        t L m d ht hm hwide hcan hp)
  · omega

/-- A late first-hit-free actual row has no positive A0 prefix of any
physically fitting width. No condition on the next row is required. -/
theorem first_hit_positive_A0_prefix_impossible
    (t L m : Nat) (d : Nat → Nat)
    (ht : 129 ≤ t) (hm : 1 ≤ m) (hfit : m + 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) : False := by
  obtain ⟨_hwidth,_f,_hf,_hc,_hword,hpal,_hvalue⟩ :=
    actual_positive_A0_has_earlier_palindrome t L m d ht hm hfit hcan hp
  exact (hfirst (t - 2) (by omega)) hpal

end Actual196AZeroCompletePrefix

#print axioms Actual196AZeroCompletePrefix.actual_positive_A0_has_earlier_palindrome
#print axioms Actual196AZeroCompletePrefix.first_hit_positive_A0_prefix_impossible

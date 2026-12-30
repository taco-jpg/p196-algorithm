import P196.Agent104P620Witness.PalindromeBridge
import P196.Direct196Nongrowth.KFourUnitFourReturnPhysicalControl

/-!
An additive incoming-image obstruction for the one fixed ReturnEndpoint
control. SOURCE_ONLY_UNCOMPILED. This excludes the selected numeric Z
allocation, not every digit allocation with its paired columns and not
the original K4 branch. No earlier local row is constructed.
-/
namespace Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge
open Direct196Nongrowth.KFourUnitFourReturnPhysicalControl

set_option autoImplicit false
set_option Elab.async false

/-- The two output digits use the SAME symmetric input coefficient.
True incoming carries are bounded by one. This permits neither 4/8
orientation here; the displayed orientation is all the application needs.
No overflow or terminal carry hypothesis is used by this scalar result. -/
theorem four_eight_reflection_impossible
    (q : Nat → Nat) (L i : Nat)
    (hq : ∀ k, k < L → q k ≤ 18)
    (hsym : ∀ k, k < L → q k = q (L - 1 - k))
    (hi : i < L)
    (h4 : output q i = 4)
    (h8 : output q (L - 1 - i) = 8) : False := by
  have hmir : L - 1 - i < L := by omega
  have hlow := carry_bounded q L hq i (by omega)
  have hhigh := carry_bounded q L hq (L - 1 - i) (by omega)
  have hleft := column_equation q i
  have hright := column_equation q (L - 1 - i)
  have hsame := hsym i hi
  rw [h4] at hleft
  rw [h8, ← hsame] at hright
  by_cases hnext : carry q (i + 1) ≤ carry q (L - 1 - i + 1)
  · omega
  · omega

/-- The independently canonical target supplies its own width and digits.
A lead above one rules out a growth-created leading one by the existing
PalindromeBridge theorem. Canonical uniqueness then derives equal width
and the full digit map. Zero source is handled separately. -/
theorem canonical_four_eight_not_image
    (N W i : Nat) (e : Nat → Nat)
    (ht : Canonical N e W)
    (hlead : 1 < e (W - 1))
    (hi : i < W)
    (h4 : e i = 4)
    (h8 : e (W - 1 - i) = 8)
    (n : Nat) : step n ≠ N := by
  intro hstep
  by_cases hn : n = 0
  · subst n
    have hzero : step 0 = 0 := by decide
    have hpos := value_positive e W ht.1 ht.2.2.1
    rw [ht.2.2.2] at hpos
    omega
  · obtain ⟨d, L, hs⟩ := canonical_exists n (by omega)
    have hng : carry (columnSum d L) L = 0 :=
      no_overflow_of_target_leading_gt_one hs ht hstep hlead
    have hnext : Canonical N (output (columnSum d L)) L := by
      rw [← hstep]
      exact canonical_next_no_overflow n d L hs hng
    obtain ⟨hwidth, hdigits⟩ := canonical_unique hnext ht
    subst W
    have hmir : L - 1 - i < L := by omega
    have hOut4 : output (columnSum d L) i = 4 :=
      (hdigits i hi).trans h4
    have hOut8 : output (columnSum d L) (L - 1 - i) = 8 :=
      (hdigits (L - 1 - i) hmir).trans h8
    exact four_eight_reflection_impossible (columnSum d L) L i
      (columnSum_bounded d L hs.2.1) (columnSum_symmetric d L)
      hi hOut4 hOut8

/-- The exact exterior digits of the frozen selected oldest row.
The units digit is retained explicitly even though leading2 and the
inner4/8 pair already suffice for the obstruction. -/
theorem fixed_oldest_digits :
    fixedWidth 0 = 50 ∧
    fixedDigits 0 0 = 1 ∧
    fixedDigits 0 (fixedWidth 0 - 1) = 2 ∧
    fixedDigits 0 1 = 4 ∧
    fixedDigits 0 (fixedWidth 0 - 1 - 1) = 8 := by decide

/-- No decimal reverse-add predecessor of the selected fixed Z exists.
Its units/leading digits are 1/2; the decisive inner pair is 4/8.
The target width50 and the required index bound are computed internally. -/
theorem fixed_oldest_not_in_step_image (n : Nat) :
    step n ≠ fixedValue 0 := by
  have hDigits := fixed_oldest_digits
  have hW := hDigits.1
  have hLead := hDigits.2.2.1
  exact canonical_four_eight_not_image (fixedValue 0) (fixedWidth 0) 1
    (fixedDigits 0) (physical_control.canonical 0 (by decide))
    (by omega) (by omega) hDigits.2.2.2.1 hDigits.2.2.2.2 n

/-- Positive-clock exclusion for this exact selected integer only. -/
theorem fixed_oldest_not_at_positive_clock (k : Nat) (hk : 0 < k) :
    orbit 196 k ≠ fixedValue 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact fixed_oldest_not_in_step_image (orbit 196 j)

/-- The original age110 guard supplies a positive t-8 clock internally.
The statement does not identify every actual row with this allocation. -/
theorem fixed_oldest_not_at_original_clock (t : Nat) (ht : 110 ≤ t) :
    orbit 196 (t - 8) ≠ fixedValue 0 := by
  exact fixed_oldest_not_at_positive_clock (t - 8) (by omega)

/-- Exact connection to the earlier-edge obligation isolated in the
unchanged physical-control source. No new original29 assumption is used. -/
theorem original_row_occurrence_false (t : Nat) :
    ¬ OriginalRowOccurrence t := by
  intro hOcc
  exact fixed_oldest_not_in_step_image (orbit 196 (t - 9))
    (occurrence_requires_incoming t hOcc)

#print axioms four_eight_reflection_impossible
#print axioms canonical_four_eight_not_image
#print axioms fixed_oldest_digits
#print axioms fixed_oldest_not_in_step_image
#print axioms fixed_oldest_not_at_positive_clock
#print axioms fixed_oldest_not_at_original_clock
#print axioms original_row_occurrence_false

end Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry

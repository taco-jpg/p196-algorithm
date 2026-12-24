import P196.Direct196Nongrowth.Original1110Grammar
import P196.Direct196Nongrowth.OriginalSourceCanonical

/-!
# Canonical exactness of the complete original-source 1110 language

Source draft; native verification is pending. The original canonical
integer and its actual time-one representation are retained. The physical
width is derived from the original carry, including in the reverse direction.
No independent intermediate word or final-carry premise is introduced.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact original-source criterion for three overflowing additions and
a palindromic fourth ordinary output. -/
theorem canonical_three_overflows_fourth_palindrome_iff_original
    (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i) :
    (carry r L = 1 ∧
      carry (nextColumns r L) (L + 1) = 1 ∧
      carry (nextColumns (nextColumns r L) (L + 1)) ((L + 1) + 1) = 1 ∧
      Palindrome (orbit n 4)) ↔ Original1110Grammar r L := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) r
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d r L 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth r L) at he
  change ∀ i, i < nextWidth r L →
    columnSum e (nextWidth r L) i = nextColumns r L i at her
  constructor
  · rintro ⟨hfirst, hsecond, hthird, hpal⟩
    have hw : nextWidth r L = L + 1 := by
      simp only [nextWidth, hfirst, Nat.one_ne_zero, if_false]
    rw [hw] at he her
    have hpal' : Palindrome (orbit (orbit n 1) 3) := by
      rw [← LychrelCertificates.orbit_add]
      exact hpal
    have hsource :=
      (canonical_two_overflows_third_palindrome_iff_original
        (orbit n 1) e (nextColumns r L) (L + 1) he her).mp
          ⟨hsecond, hthird, hpal'⟩
    exact (overflow_then_original110_iff_original1110 r L ha).mp
      ⟨hfirst, hsource⟩
  · intro hsource
    obtain ⟨hfirst, hgrammar⟩ :=
      (overflow_then_original110_iff_original1110 r L ha).mpr hsource
    have hw : nextWidth r L = L + 1 := by
      simp only [nextWidth, hfirst, Nat.one_ne_zero, if_false]
    rw [hw] at he her
    obtain ⟨hsecond, hthird, hfourth⟩ :=
      (canonical_two_overflows_third_palindrome_iff_original
        (orbit n 1) e (nextColumns r L) (L + 1) he her).mpr hgrammar
    rw [← LychrelCertificates.orbit_add] at hfourth
    exact ⟨hfirst, hsecond, hthird, hfourth⟩

/-- Exact ordinary-clock specialization to the supplied original row of
the actual196 orbit; the target is at t+4. -/
theorem actual196_three_overflows_fourth_palindrome_iff_original
    (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i) :
    (carry r L = 1 ∧
      carry (nextColumns r L) (L + 1) = 1 ∧
      carry (nextColumns (nextColumns r L) (L + 1)) ((L + 1) + 1) = 1 ∧
      Palindrome (orbit 196 (t + 4))) ↔ Original1110Grammar r L := by
  have h := canonical_three_overflows_fourth_palindrome_iff_original
    (orbit 196 t) d r L hcan hrep
  rw [← LychrelCertificates.orbit_add] at h
  exact h

#print axioms canonical_three_overflows_fourth_palindrome_iff_original
#print axioms actual196_three_overflows_fourth_palindrome_iff_original

end Direct196Nongrowth

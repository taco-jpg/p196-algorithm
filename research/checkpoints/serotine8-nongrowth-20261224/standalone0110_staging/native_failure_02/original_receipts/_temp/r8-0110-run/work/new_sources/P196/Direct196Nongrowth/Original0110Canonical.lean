import P196.Direct196Nongrowth.Original0110Grammar
import P196.Direct196Nongrowth.OriginalSourceCanonical

/-!
# Canonical exactness of the complete original-source 0110 grammar

INACTIVE SOURCE DRAFT: compilation and kernel replay are pending.

The first successor is the actual ordinary integer at clock one, with
physical width derived from the original zero carry. The accepted complete
110 criterion then supplies both following overflows and the ordinary
fourth-output palindrome. No final-carry premise or first-hit claim is added.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact original-source criterion for a nongrowing first addition, two
following overflowing additions, and a palindromic fourth ordinary output.
All three physical carry tests belong to the same canonical ordinary orbit. -/
theorem canonical_nongrowth_two_overflows_fourth_palindrome_iff_original
    (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i) :
    (carry r L = 0 ∧
      carry (nextColumns r L) L = 1 ∧
      carry (nextColumns (nextColumns r L) L) (L + 1) = 1 ∧
      Palindrome (orbit n 4)) ↔ Original0110Grammar r L := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) r
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d r L 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth r L) at he
  change ∀ i, i < nextWidth r L →
    columnSum e (nextWidth r L) i = nextColumns r L i at her
  constructor
  · rintro ⟨hfirst, hsecond, hthird, hpal⟩
    have hw : nextWidth r L = L := by
      simp only [nextWidth, hfirst, if_true]
    rw [hw] at he her
    have hpal' : Palindrome (orbit (orbit n 1) 3) := by
      rw [← LychrelCertificates.orbit_add]
      exact hpal
    have hsource :=
      (canonical_two_overflows_third_palindrome_iff_original
        (orbit n 1) e (nextColumns r L) L he her).mp
          ⟨hsecond, hthird, hpal'⟩
    exact (nongrowth_then_original110_iff_original0110 r L ha).mp
      ⟨hfirst, hsource⟩
  · intro hsource
    obtain ⟨hfirst, hgrammar⟩ :=
      (nongrowth_then_original110_iff_original0110 r L ha).mpr hsource
    have hw : nextWidth r L = L := by
      simp only [nextWidth, hfirst, if_true]
    rw [hw] at he her
    obtain ⟨hsecond, hthird, hfourth⟩ :=
      (canonical_two_overflows_third_palindrome_iff_original
        (orbit n 1) e (nextColumns r L) L he her).mpr hgrammar
    rw [← LychrelCertificates.orbit_add] at hfourth
    exact ⟨hfirst, hsecond, hthird, hfourth⟩

/-- The complete original 0110 criterion at every supplied canonical
representation of the actual 196 orbit, with ordinary target time t+4. -/
theorem actual196_nongrowth_two_overflows_fourth_palindrome_iff_original
    (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i) :
    (carry r L = 0 ∧
      carry (nextColumns r L) L = 1 ∧
      carry (nextColumns (nextColumns r L) L) (L + 1) = 1 ∧
      Palindrome (orbit 196 (t + 4))) ↔ Original0110Grammar r L := by
  have h := canonical_nongrowth_two_overflows_fourth_palindrome_iff_original
    (orbit 196 t) d r L hcan hrep
  rw [← LychrelCertificates.orbit_add] at h
  exact h

#print axioms canonical_nongrowth_two_overflows_fourth_palindrome_iff_original
#print axioms actual196_nongrowth_two_overflows_fourth_palindrome_iff_original

end Direct196Nongrowth

import P196.Direct196Nongrowth.OriginalSourceCanonical

/-!
# Original-source 110 adapter at the actual first-hit clock

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

The two supplied canonical words belong to the same ordinary 196 orbit
at t-2 and t-1. The later source overflows and the output at t+1 is a
palindrome. Under these hypotheses, the earlier source overflows exactly
when its own complete column word satisfies Original110Grammar.

This is a conditional refinement of the one-step nongrowth entry branch.
It does not assert that the earlier carry is one. The preceding-zero
alternative is retained.

Only the accepted OriginalSourceCanonical module is imported. Canonical
width and digit uniqueness are consumed from decimalLength_of_canonical
and value_injective already present in the foundation import closure.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Bind the original-source 110 grammar to the actual predecessor of
the supplied overflowing source, with the ordinary t+1 endpoint fixed. -/
theorem one_entry_overflow_iff_original
    (t U W : Nat) (h g : Nat → Nat)
    (ht : 2 ≤ t)
    (hh : Canonical (orbit 196 (t - 2)) h U)
    (hg : Canonical (orbit 196 (t - 1)) g W)
    (hnext : carry (columnSum g W) W = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    carry (columnSum h U) U = 1 ↔
      Original110Grammar (columnSum h U) U := by
  have htime : t - 2 + 3 = t + 1 := by omega
  have hcriterion := actual196_two_overflows_third_palindrome_iff_original
    (t - 2) h (columnSum h U) U hh (fun _ _ => rfl)
  rw [htime] at hcriterion
  constructor
  · intro hprevious
    obtain ⟨e, he, her⟩ := iterPairs_representation
      (orbit 196 (t - 2)) h (columnSum h U) U 1 hh (fun _ _ => rfl)
    change Canonical (orbit (orbit 196 (t - 2)) 1) e
      (nextWidth (columnSum h U) U) at he
    change ∀ i, i < nextWidth (columnSum h U) U →
      columnSum e (nextWidth (columnSum h U) U) i =
        nextColumns (columnSum h U) U i at her
    have hw : nextWidth (columnSum h U) U = U + 1 := by
      simp only [nextWidth, hprevious, Nat.one_ne_zero, if_false]
    rw [hw] at he her
    have htimeOne : t - 2 + 1 = t - 1 := by omega
    rw [← LychrelCertificates.orbit_add, htimeOne] at he
    have hwidth : U + 1 = W :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 (t - 1)) e (U + 1) he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 (t - 1)) g W hg)
    rw [hwidth] at he her
    have hdigits : ∀ i, i < W → e i = g i :=
      DecimalDigits.value_injective e g W he.2.1 hg.2.1
        (he.2.2.2.trans hg.2.2.2.symm)
    have hcolumns : ∀ i, i < W →
        nextColumns (columnSum h U) U i = columnSum g W i := by
      intro i hi
      calc
        nextColumns (columnSum h U) U i = columnSum e W i := (her i hi).symm
        _ = columnSum g W i := by
          simp only [columnSum, reflected]
          rw [hdigits i hi, hdigits (W - 1 - i) (by omega)]
    have hsecond : carry (nextColumns (columnSum h U) U) (U + 1) = 1 := by
      rw [hwidth]
      exact (carry_congr_upto (nextColumns (columnSum h U) U)
        (columnSum g W) W hcolumns W (Nat.le_refl W)).trans hnext
    exact hcriterion.mp ⟨hprevious, hsecond, hpal⟩
  · intro hgrammar
    exact (hcriterion.mpr hgrammar).1

#print axioms one_entry_overflow_iff_original

end Direct196Nongrowth

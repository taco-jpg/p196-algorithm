import P196.Direct196Nongrowth.NongrowthOddBlockModFour
import P196.Direct196Nongrowth.Original1110Canonical
import P196.Direct196Nongrowth.AllHighCanonical

/-!
# Central odd-block obstruction at the actual original1110 ancestor

Source draft: native verification is pending, including the new physical
NongrowthOddBlockModFour dependency. The current complete row represents
the same actual196 integer. Its actual preceding canonical row is recovered
at t-1, with exact width and column transport. Its preceding carry0 is
derived from the accepted original1110 exterior18, not assumed.

The odd/non9 central-block and even-exterior premises are explicit. This
excludes a subclass of the complete1110 source language; it does not claim
all-time avoidance of that language or a solution of P196.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- A positive-time actual1110 row with an even exterior and a complete
central block of odd nonnine coefficients has central length divisible
by four. The actual incoming nongrowth is a conclusion of the proof. -/
theorem actual196_original1110_central_odd_block_mod_four
    (t a L : Nat) (d r : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hgrammar : Original1110Grammar r L)
    (ha : 2 * a < L)
    (heven : ∀ j, j < a → r j % 2 = 0)
    (hodd : ∀ j, a ≤ j → j < L - a → r j % 2 = 1 ∧ r j ≠ 9) :
    (L - 2 * a) % 4 = 0 := by
  obtain ⟨hfirst, hsecond, hthird, hpal⟩ :=
    (actual196_three_overflows_fourth_palindrome_iff_original
      t d r L hcan hrep).mpr hgrammar
  have hcurrentWidth : nextWidth r L = L + 1 := by
    simp only [nextWidth, hfirst, Nat.one_ne_zero, if_false]
  have hheader := actual196_nine_high_fourth_palindrome_ancestry
    t d r L hcan hrep
    (by simpa only [hcurrentWidth] using hsecond)
    (by simpa only [hcurrentWidth] using hthird) hpal
  have hhead : r 0 = 18 := by
    rcases hheader.2.2.2.2 with hzero | hone
    · have hz := hzero.1
      omega
    · exact hone.2.1

  obtain ⟨f, U, hf⟩ := canonical_exists (orbit 196 (t - 1))
    (orbit_positive 196 (by decide) (t - 1))
  let p : Nat → Nat := columnSum f U
  have hp : Admissible U p :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) f U hf
  obtain ⟨e, he, her⟩ := iterPairs_representation
    (orbit 196 (t - 1)) f p U 1 hf (fun _ _ => rfl)
  change Canonical (orbit (orbit 196 (t - 1)) 1) e
    (nextWidth p U) at he
  change ∀ j, j < nextWidth p U →
    columnSum e (nextWidth p U) j = nextColumns p U j at her
  have htime : t - 1 + 1 = t := by omega
  rw [← LychrelCertificates.orbit_add, htime] at he
  have hw : nextWidth p U = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) e (nextWidth p U) he).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) d L hcan)
  rw [hw] at he her
  have hdigits : ∀ j, j < L → e j = d j :=
    DecimalDigits.value_injective e d L he.2.1 hcan.2.1
      (he.2.2.2.trans hcan.2.2.2.symm)
  have hcolumns : ∀ j, j < L → nextColumns p U j = r j := by
    intro j hj
    calc
      nextColumns p U j = columnSum e L j := (her j hj).symm
      _ = columnSum d L j := by
        simp only [columnSum, reflected]
        rw [hdigits j hj, hdigits (L - 1 - j) (by omega)]
      _ = r j := hrep j hj
  have hng : carry p U = 0 := by
    by_cases hz : carry p U = 0
    · exact hz
    · have hbound := carry_bounded p U hp.2.2.1 U (Nat.le_refl U)
      have hone : carry p U = 1 := by omega
      have hemit := RunAncestry.next_overflow_zero p U hp hone
      have hzero := hcolumns 0 hcan.1
      omega
  have hpreviousWidth : nextWidth p U = U := by
    simp only [nextWidth, hng, if_true]
  have hU : U = L := hpreviousWidth.symm.trans hw
  have heven' : ∀ j, j < a → nextColumns p U j % 2 = 0 := by
    intro j hj
    simpa only [hcolumns j (by omega)] using heven j hj
  have hodd' : ∀ j, a ≤ j → j < U - a →
      nextColumns p U j % 2 = 1 ∧ nextColumns p U j ≠ 9 := by
    intro j hja hjU
    simpa only [hcolumns j (by omega)] using hodd j hja (by omega)
  have hblock := nongrowth_central_odd_block_mod_four
    p U a hp hng (by omega) heven' hodd'
  simpa only [hU] using hblock

#print axioms actual196_original1110_central_odd_block_mod_four

end Direct196Nongrowth

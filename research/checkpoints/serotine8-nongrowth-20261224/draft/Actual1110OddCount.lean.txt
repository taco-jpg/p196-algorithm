import P196.Direct196Nongrowth.NongrowthOddCountParity
import P196.Direct196Nongrowth.Original1110Canonical
import P196.Direct196Nongrowth.AllHighCanonical

/-!
# Complete nonnine halfword parity on the actual original1110 row

INACTIVE SOURCE DRAFT. Strict compilation, official same-object replay,
and a complete imported-type/axiom audit are pending.

The result retains the same actual row and its actual predecessor at t-1.
Incoming nongrowth and the preceding width are derived from the accepted
original1110 exterior18. The parity hypothesis does not require a single
odd component, an even exterior prefix, or an independently chosen source.
No avoidance of every1110 row or all-time P196 verdict is claimed.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- A complete nonnine actual1110 row of even width has an even number of
odd coefficients in its halfword. The same actual incoming canonical row
is returned, with its derived nongrowth and complete successor binding. -/
theorem actual196_original1110_nonnine_halfcount
    (t H : Nat) (d r : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (2 * H))
    (hrep : ∀ i, i < 2 * H → columnSum d (2 * H) i = r i)
    (hgrammar : Original1110Grammar r (2 * H))
    (hnine : ∀ i, i < 2 * H → r i ≠ 9) :
    oddCoefficientCount r H % 2 = 0 ∧
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) f (2 * H) ∧
      carry (columnSum f (2 * H)) (2 * H) = 0 ∧
      ∀ i, i < 2 * H →
        nextColumns (columnSum f (2 * H)) (2 * H) i = r i := by
  obtain ⟨hfirst, hsecond, hthird, hpal⟩ :=
    (actual196_three_overflows_fourth_palindrome_iff_original
      t d r (2 * H) hcan hrep).mpr hgrammar
  have hcurrentWidth : nextWidth r (2 * H) = 2 * H + 1 := by
    simp only [nextWidth, hfirst, Nat.one_ne_zero, if_false]
  have hheader := actual196_nine_high_fourth_palindrome_ancestry
    t d r (2 * H) hcan hrep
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
  have hw : nextWidth p U = 2 * H :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) e (nextWidth p U) he).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) d (2 * H) hcan)
  rw [hw] at he her
  have hdigits : ∀ j, j < 2 * H → e j = d j :=
    DecimalDigits.value_injective e d (2 * H) he.2.1 hcan.2.1
      (he.2.2.2.trans hcan.2.2.2.symm)
  have hcolumns : ∀ j, j < 2 * H → nextColumns p U j = r j := by
    intro j hj
    calc
      nextColumns p U j = columnSum e (2 * H) j := (her j hj).symm
      _ = columnSum d (2 * H) j := by
        simp only [columnSum, reflected]
        rw [hdigits j hj, hdigits (2 * H - 1 - j) (by omega)]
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
  have hU : U = 2 * H := hpreviousWidth.symm.trans hw
  subst U
  have hn : ∀ j, j < 2 * H → nextColumns p (2 * H) j ≠ 9 := by
    intro j hj
    simpa only [hcolumns j hj] using hnine j hj
  have hcount := nongrowth_even_width_odd_count p H hp hng hn
  have htransport : ∀ k, k ≤ H →
      oddCoefficientCount (nextColumns p (2 * H)) k =
        oddCoefficientCount r k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change oddCoefficientCount (nextColumns p (2 * H)) k +
          nextColumns p (2 * H) k % 2 = oddCoefficientCount r k + r k % 2
      rw [ih (by omega), hcolumns k (by omega)]
  rw [htransport H (Nat.le_refl H)] at hcount
  exact ⟨hcount, f, hf, hng, hcolumns⟩

#print axioms actual196_original1110_nonnine_halfcount

end Direct196Nongrowth

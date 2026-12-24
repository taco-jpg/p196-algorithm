import P196.Direct196Nongrowth.Incoming1110LowRuns

/-!
# Low-flank double nine-runs in an actual incoming1110 history

Inactive source draft: compilation, same-object replay, and axiom audit
remain pending. The original source, both actual overflowing successors,
and the complete successor grammar are retained throughout.

The zero-right boundary is the reflected physical instance of the existing
zero-left theorem. The public theorem classifies the two original low
flanks of a maximal nine-run of length exactly two.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Reflection uses the same original word and its actual successor widths.
Both maximality guards are transported from the original maximal run. -/
private theorem incoming1110_zero_right_boundary
    (r : Nat → Nat) (L a b : Nat)
    (ha : Admissible L r) (hg : carry r L = 1)
    (hsource : Original110Grammar (nextColumns r L) (L + 1))
    (hr : MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hlen : a + 1 < b) (hl : r (a - 1) < 9) (hzero : r b = 0) :
    nextColumns (nextColumns r L) (L + 1) b = 8 := by
  have hleftMirror : r (L - b - 1) = r b := by
    have hs := ha.2.2.2.1 b hbr
    rw [show L - 1 - b = L - b - 1 by omega] at hs
    exact hs.symm
  have hrightMirror : r (L - a) = r (a - 1) := by
    have hs := ha.2.2.2.1 (a - 1) (by omega)
    rw [show L - 1 - (a - 1) = L - a by omega] at hs
    exact hs.symm
  have hleftGuard : r (a - 1) ≠ 9 :=
    hr.2.2.2.1.resolve_left (by omega)
  have hrightGuard : r b ≠ 9 :=
    hr.2.2.2.2.resolve_left (by omega)
  have hmirror : MaximalRun r L 9 (L - b) (L - a) := by
    refine ⟨by omega, by omega, ?_, Or.inr ?_, Or.inr ?_⟩
    · exact band_mirror r L a b 9 ha hr.2.1 hr.2.2.1
    · rw [hleftMirror]
      exact hrightGuard
    · rw [hrightMirror]
      exact hleftGuard
  have hzeroMirror : r (L - b - 1) = 0 :=
    hleftMirror.trans hzero
  have hlowMirror : r (L - a) < 9 := by
    rw [hrightMirror]
    exact hl
  have hboundary :=
    incoming1110_zero_left_boundary r L (L - b) (L - a)
      ha hg hsource hmirror (by omega) (by omega) (by omega)
      hzeroMirror hlowMirror
  have hwidth : nextWidth r L = L + 1 := by simp [nextWidth, hg]
  have hq := NormalizationBridge.admissible_next r L ha
  rw [hwidth] at hq
  have hqc :=
    ((overflow_successor_local_iff_original (nextColumns r L) (L + 1) hq).mpr
      hsource).1
  have ht := NormalizationBridge.admissible_next (nextColumns r L) (L + 1) hq
  have htWidth : nextWidth (nextColumns r L) (L + 1) = (L + 1) + 1 := by
    simp [nextWidth, hqc]
  rw [htWidth] at ht
  have hsym := ht.2.2.2.1 (L - b + 1) (by omega)
  rw [show (L + 1) + 1 - 1 - (L - b + 1) = b by omega] at hsym
  exact hsym.symm.trans hboundary

/-- The original low flanks of an internal maximal double nine-run satisfy
one of these three necessary alternatives in the complete actual history.
This is not a sufficiency or orbit-membership assertion. -/
theorem incoming1110_low_double_guard
    (r : Nat → Nat) (L a b : Nat)
    (ha : Admissible L r) (hg : carry r L = 1)
    (hsource : Original110Grammar (nextColumns r L) (L + 1))
    (hr : MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hdouble : b = a + 2) (hl : r (a - 1) < 9) (hh : r b < 9) :
    ((r (a - 1) = 0 ∧ r b = 1) ∨
      (r (a - 1) = 1 ∧ r b = 0) ∨
      (1 ≤ r (a - 1) ∧ 1 ≤ r b ∧ r (a - 1) + r b ≤ 9)) := by
  let q : Nat → Nat := nextColumns r L
  let t : Nat → Nat := nextColumns q (L + 1)
  have hwidth : nextWidth r L = L + 1 := by simp [nextWidth, hg]
  have hq := NormalizationBridge.admissible_next r L ha
  rw [hwidth] at hq
  change Admissible (L + 1) q at hq
  change Original110Grammar q (L + 1) at hsource
  obtain ⟨hqc, hlocal⟩ :=
    (overflow_successor_local_iff_original q (L + 1) hq).mpr hsource
  change LocalSmallGrammar t ((L + 1) + 1) at hlocal
  have hkl : kap (r (a - 1)) = 0 := if_neg (by omega)
  have hkr : kap (r b) = 0 := if_neg (by omega)
  have hleftMod : r (a - 1) % 10 = r (a - 1) :=
    Nat.mod_eq_of_lt (by omega)
  have hrightMod : r b % 10 = r b :=
    Nat.mod_eq_of_lt (by omega)
  obtain ⟨hband, hleft, hright⟩ :=
    nine_run_original_overflow_emission r L a b ha hr hal hbr hg
  have hqa : q a = 9 + r (a - 1) := by
    simpa [q, hkl, hkr, hleftMod] using hleft
  have hqMiddle : q (a + 1) = 18 := by
    simpa [q, hkl, hkr] using hband (a + 1) (by omega) (by omega)
  have hqb : q b = 9 + r b := by
    simpa [q, hkl, hkr, hrightMod] using hright
  have hindexLeft : a + 1 - 1 = a := by omega
  have hindexRight : b - 1 = a + 1 := by omega
  have hbase18 : base 18 = 9 := by decide
  have hbase8 : base 8 = 8 := by decide
  have hleftPositive (hp : 1 ≤ r (a - 1)) :
      t (a + 1) = 9 + r (a - 1) ∧
        base (t (a + 1)) = r (a - 1) := by
    have hk : kap (9 + r (a - 1)) = 1 := if_pos (by omega)
    have hbaseHead : base (q a) = r (a - 1) := by
      rw [hqa]
      simp only [base, hk, Nat.mul_one]
      omega
    have hprev : q (a + 1 - 1) ≠ 9 := by
      rw [hindexLeft, hqa]
      omega
    have hcur : q (a + 1) ≠ 9 := by rw [hqMiddle]; decide
    have hemit := overflow_reset_pair q (L + 1) (a + 1)
      hq hqc (by omega) (by omega) hprev hcur
    have hemit' : t (a + 1) = r (a - 1) + 9 := by
      simpa only [t, hindexLeft, hbaseHead, hqMiddle, hbase18] using hemit
    have htEq : t (a + 1) = 9 + r (a - 1) := by omega
    refine ⟨htEq, ?_⟩
    rw [htEq]
    simp only [base, hk, Nat.mul_one]
    omega
  have hrightPositive (hp : 1 ≤ r b) :
      t b = 9 + r b ∧ base (t b) = r b := by
    have hk : kap (9 + r b) = 1 := if_pos (by omega)
    have hbaseLast : base (q b) = r b := by
      rw [hqb]
      simp only [base, hk, Nat.mul_one]
      omega
    have hprev : q (b - 1) ≠ 9 := by
      rw [hindexRight, hqMiddle]
      decide
    have hcur : q b ≠ 9 := by rw [hqb]; omega
    have hemit := overflow_reset_pair q (L + 1) b
      hq hqc (by omega) (by omega) hprev hcur
    have htEq : t b = 9 + r b := by
      simpa only [t, hindexRight, hqMiddle, hbase18, hbaseLast] using hemit
    refine ⟨htEq, ?_⟩
    rw [htEq]
    simp only [base, hk, Nat.mul_one]
    omega
  have hadjacent (hleftNe : t (a + 1) ≠ 9) (hrightNe : t b ≠ 9) :
      base (t (a + 1)) + base (t b) ≤ 9 := by
    have hprev : t (b - 1) ≠ 9 := by
      simpa only [hindexRight] using hleftNe
    simpa only [hindexRight] using
      hlocal.2.1 b (by omega) (by omega) hprev hrightNe
  by_cases hzeroLeft : r (a - 1) = 0
  · have htLeft : t (a + 1) = 8 :=
      incoming1110_zero_left_boundary r L a b ha hg hsource
        hr hal hbr (by omega) hzeroLeft hh
    have hleftNe : t (a + 1) ≠ 9 := by rw [htLeft]; decide
    by_cases hzeroRight : r b = 0
    · have htRight : t b = 8 :=
        incoming1110_zero_right_boundary r L a b ha hg hsource
          hr hal hbr (by omega) hl hzeroRight
      have hrightNe : t b ≠ 9 := by rw [htRight]; decide
      have hbound := hadjacent hleftNe hrightNe
      rw [htLeft, htRight, hbase8] at hbound
      omega
    · have hpositiveRight : 1 ≤ r b := by omega
      obtain ⟨htRight, hbaseRight⟩ := hrightPositive hpositiveRight
      have hrightNe : t b ≠ 9 := by rw [htRight]; omega
      have hbound := hadjacent hleftNe hrightNe
      rw [htLeft, hbase8, hbaseRight] at hbound
      have honeRight : r b = 1 := by omega
      exact Or.inl ⟨hzeroLeft, honeRight⟩
  · have hpositiveLeft : 1 ≤ r (a - 1) := by omega
    obtain ⟨htLeft, hbaseLeft⟩ := hleftPositive hpositiveLeft
    have hleftNe : t (a + 1) ≠ 9 := by rw [htLeft]; omega
    by_cases hzeroRight : r b = 0
    · have htRight : t b = 8 :=
        incoming1110_zero_right_boundary r L a b ha hg hsource
          hr hal hbr (by omega) hl hzeroRight
      have hrightNe : t b ≠ 9 := by rw [htRight]; decide
      have hbound := hadjacent hleftNe hrightNe
      rw [hbaseLeft, htRight, hbase8] at hbound
      have honeLeft : r (a - 1) = 1 := by omega
      exact Or.inr (Or.inl ⟨honeLeft, hzeroRight⟩)
    · have hpositiveRight : 1 ≤ r b := by omega
      obtain ⟨htRight, hbaseRight⟩ := hrightPositive hpositiveRight
      have hrightNe : t b ≠ 9 := by rw [htRight]; omega
      have hbound := hadjacent hleftNe hrightNe
      rw [hbaseLeft, hbaseRight] at hbound
      exact Or.inr (Or.inr ⟨hpositiveLeft, hpositiveRight, hbound⟩)

#print axioms incoming1110_low_double_guard

end Direct196Nongrowth


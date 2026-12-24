import P196.Direct196Nongrowth.ThirdCoefficient
import P196.Direct196Nongrowth.IncomingNineEighteen

/-!
# The third source coefficient after a nine-eighteen exterior

The accepted third-column restriction forces the next source coefficient
to be one or ten. If this complete word has an actual predecessor, the
eighteen inherited from that predecessor excludes one. The predecessor's
third coefficient is then one or ten at a proved physical interior index.

This source-only refinement retains the complete words and actual widths.
It makes no first-hit or entry claim for the orbit starting at 196.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- In the eighteen branch of the source prefix, the complete source has
width at least four and its third coefficient is exactly one or ten. -/
theorem overflow_before_small_grammar_eighteen_third
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hsecond : q 1 = 18) :
    4 ≤ L ∧ (q 2 = 1 ∨ q 2 = 10) := by
  obtain ⟨hwide, hhead, _⟩ :=
    overflow_before_small_grammar_prefix q L ha hg hgrammar
  have hthree : 3 ≤ L := by
    by_cases htwo : L = 2
    · have hs := ha.2.2.2.1 0 ha.1
      rw [show L - 1 - 0 = 1 by omega] at hs
      omega
    · omega
  have hthird := overflow_before_small_grammar_third q L ha hg hgrammar
  have hnon : q 2 ≠ 9 := by
    intro hnine
    have hsmall := hthird.1 hnine
    rw [hsecond] at hsmall
    omega
  have hdata := hthird.2 hnon
  rw [hsecond] at hdata
  change (9 + base (q 2) ≠ 9 ∧
    8 + base (9 + base (q 2)) ≤ 9) at hdata
  obtain ⟨hnextNon, hsmall⟩ := hdata
  have hpositive : 0 < base (q 2) := by omega
  have hkap : kap (9 + base (q 2)) = 1 := if_pos (by omega)
  have hbaseNext : base (9 + base (q 2)) = base (q 2) := by
    change (9 + base (q 2)) - 9 * kap (9 + base (q 2)) = base (q 2)
    rw [hkap]
    omega
  rw [hbaseNext] at hsmall
  have hbaseOne : base (q 2) = 1 := by omega
  have hcases : q 2 = 1 ∨ q 2 = 10 := by
    unfold base kap at hbaseOne
    split at hbaseOne <;> omega
  have hfour : 4 ≤ L := by
    by_cases hshort : L = 3
    · have hs := ha.2.2.2.1 0 ha.1
      rw [show L - 1 - 0 = 2 by omega] at hs
      omega
    · omega
  exact ⟨hfour, hcases⟩

/-- For an actual predecessor, the one alternative for the successor's
third coefficient is impossible: the source eighteen contributes at least
eight there. The surviving ten forces the predecessor's third coefficient
to be one or ten. Its index is in range because the proof derives `3 ≤ L`.
All successor assumptions use the literal complete width `nextWidth r L`. -/
theorem incoming_nine_eighteen_grammar_third
    (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L)
    (hg : carry (nextColumns r L) (nextWidth r L) = 1)
    (hgrammar : LocalSmallGrammar
      (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth r L + 1))
    (hsecond : nextColumns r L 1 = 18) :
    3 ≤ L ∧ carry r L = 1 ∧ r 0 = 18 ∧ r 1 = 18 ∧
      nextColumns r L 2 = 10 ∧ (r 2 = 1 ∨ r 2 = 10) := by
  have haNext := NormalizationBridge.admissible_next r L ha
  obtain ⟨hwide, hthird⟩ := overflow_before_small_grammar_eighteen_third
    (nextColumns r L) (nextWidth r L) haNext hg hgrammar hsecond
  obtain ⟨_, hhead, _⟩ := overflow_before_small_grammar_prefix
    (nextColumns r L) (nextWidth r L) haNext hg hgrammar
  obtain ⟨hover, hr0, hr1⟩ := incoming_nine_eighteen r L ha hL hhead hsecond
  have hwidth : nextWidth r L = L + 1 := by simp [nextWidth, hover]
  have hthree : 3 ≤ L := by
    rw [hwidth] at hwide
    omega
  have hc2 := carry_reset r L 18 1 ha (by omega) hr1 (by decide)
  change carry r 2 = 1 at hc2
  have hhigh := carry_bounded r L ha.2.2.1 (L - 2) (by omega)
  have hemit := next_overflow_pos r L 2 ha hover (by decide) (by omega)
  simp only [Nat.reduceSub] at hemit
  rw [hc2, hr1] at hemit
  have hhighDigit : (18 + carry r (L - 2)) % 10 =
      8 + carry r (L - 2) := by omega
  rw [hhighDigit] at hemit
  have hthirdTen : nextColumns r L 2 = 10 := by
    rcases hthird with hone | hten
    · omega
    · exact hten
  have hrTwoNe : r 2 ≠ 9 := by
    intro hnine
    rw [hnine, hthirdTen] at hemit
    omega
  have hpair := overflow_reset_pair r L 2 ha hover (by decide) (by omega)
    (by simpa only [Nat.reduceSub] using (show r 1 ≠ 9 by omega)) hrTwoNe
  simp only [Nat.reduceSub] at hpair
  have hb18 : base 18 = 9 := by decide
  rw [hthirdTen, hr1, hb18] at hpair
  have hbaseOne : base (r 2) = 1 := by omega
  have hrCases : r 2 = 1 ∨ r 2 = 10 := by
    unfold base kap at hbaseOne
    split at hbaseOne <;> omega
  exact ⟨hthree, hover, hr0, hr1, hthirdTen, hrCases⟩

#print axioms overflow_before_small_grammar_eighteen_third
#print axioms incoming_nine_eighteen_grammar_third

end Direct196Nongrowth

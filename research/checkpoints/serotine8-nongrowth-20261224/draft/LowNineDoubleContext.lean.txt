import P196.Direct196Nongrowth.SourceNineRuns
import P196.Direct196Nongrowth.TwoOverflowPrefix

/-!
# Exterior context of a low-flanked original double-nine run

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

The complete original admissible word and its actual overflowing successor
are retained. The accepted double-nine theorem supplies the two zero
flanks. The physical bounds are then derived from the original nine-high
prefix and its mirror, without imposing an extra width assumption.

The coefficients beyond those zeros may themselves be nine. Their actual
carry recurrences are retained throughout; no reset assumption is made on
either exterior coefficient or on a neighboring separate nine-run.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The scalar left after the neighboring zero has fixed one actual carry.
The remaining carry may be zero or one, including when s is neutral. -/
private theorem zero_flank_outer_scalar (s c : Nat)
    (hs : s ≤ 18) (hc : c ≤ 1)
    (hlarge : 9 ≤ s % 10 + (s + c) / 10) :
    s = 9 ∨ s = 18 := by
  omega

/-- A maximal source nine-run of length two with two low flanks has only
nine or eighteen immediately beyond its forced zero flanks. The zero
flanks lie strictly between the high source guards at one and L-2. The
exterior coefficients are physical and may coincide with those guards;
no extra width premise is imposed. -/
theorem overflow_before_small_grammar_low_nine_double_context
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b)
    (hl : q (a - 1) < 9) (hh : q b < 9) (hlen : b = a + 2) :
    2 < a ∧ b + 2 < L ∧
      (q (a - 2) = 9 ∨ q (a - 2) = 18) ∧
      (q (b + 1) = 9 ∨ q (b + 1) = 18) := by
  have hab := hr.1
  have hbL := hr.2.1
  obtain ⟨hwide, hhead, hone⟩ :=
    overflow_before_small_grammar_prefix q L ha hg hgrammar
  have hmirrorHead : q (L - 1) = 9 := by
    have hs := ha.2.2.2.1 0 ha.1
    simpa only [Nat.sub_zero] using (hs.symm.trans hhead)
  have hmirrorGuard : 10 ≤ q (L - 2) := by
    have hs := ha.2.2.2.1 1 (by omega)
    rw [show L - 1 - 1 = L - 2 by omega] at hs
    rw [← hs]
    exact hone
  have hal : 0 < a := by
    by_cases hz : a = 0
    · simp [hz, hhead] at hl
    · omega
  have hbr : b < L := by
    by_cases he : b = L
    · have hv := hr.2.2.1 (L - 2) (by omega) (by omega)
      omega
    · omega
  obtain ⟨hzeroLeft, hzeroRight⟩ :=
    overflow_before_small_grammar_low_nine_double_zero
      q L a b ha hg hgrammar hr hal hbr hl hh hlen
  have hleftNotHead : a - 1 ≠ 0 := by
    intro h
    have hz := hzeroLeft
    rw [h, hhead] at hz
    omega
  have hleftNotGuard : a - 1 ≠ 1 := by
    intro h
    have hz := hzeroLeft
    rw [h] at hz
    omega
  have hfarLeft : 2 < a := by omega
  have hrightNotHead : b ≠ L - 1 := by
    intro h
    have hz := hzeroRight
    rw [h, hmirrorHead] at hz
    omega
  have hrightNotGuard : b ≠ L - 2 := by
    intro h
    have hz := hzeroRight
    rw [h] at hz
    omega
  have hfarRight : b + 2 < L := by omega

  have hkl : kap (q (a - 1)) = 0 := by simp [hzeroLeft, kap]
  have hkr : kap (q b) = 0 := by simp [hzeroRight, kap]
  obtain ⟨hcarryLeft, hcarryRight⟩ := nine_flank_carries q L a b ha hr hal hbr
  have hband := nine_run_overflow q L a b ha hab hbL hr.2.2.1 hg
  rw [hcarryLeft, hcarryRight, hkl, hkr] at hband
  have hmiddle : nextColumns q L (a + 1) = 18 := by
    have hv := hband (a + 1) (by omega) (by omega)
    simpa using hv
  have hmiddleRight : nextColumns q L (b - 1) = 18 := by
    rw [show b - 1 = a + 1 by omega]
    exact hmiddle
  obtain ⟨hleftInt, hrightInt⟩ :=
    nine_overflow_boundaries q L a b ha hr hal hbr hg
  rw [hkl, hkr, hzeroLeft] at hleftInt
  rw [hkl, hkr, hzeroRight] at hrightInt
  have hleftNine : nextColumns q L a = 9 := by omega
  have hrightNine : nextColumns q L b = 9 := by omega
  have hleftHigh : 9 ≤ nextColumns q L (a - 1) := by
    rcases hgrammar.2.2 a hal (by omega) hleftNine with hzeros | hhighs <;> omega
  have hrightHigh : 9 ≤ nextColumns q L (b + 1) := by
    rcases hgrammar.2.2 b (by omega) (by omega) hrightNine with hzeros | hhighs <;> omega

  have hleftOuter : q (a - 2) = 9 ∨ q (a - 2) = 18 := by
    have hback := (folded_carry_transition q L (a - 1)
      (by omega) ha.2.2.2.1).2
    have hreflectedBit := carry_bounded q L ha.2.2.1
      (L - 1 - (a - 1)) (by omega)
    rw [hzeroLeft] at hback
    have hhighZero : carry q (L - (a - 1)) = 0 := by omega
    have hpreviousBit := carry_bounded q L ha.2.2.1 (a - 1) (by omega)
    have hinputBit := carry_bounded q L ha.2.2.1 (a - 2) (by omega)
    have hupdate := carry_pred q (a - 1) (by omega)
    rw [show a - 1 - 1 = a - 2 by omega] at hupdate
    have hemit := next_overflow_pos q L (a - 1) ha hg (by omega) (by omega)
    rw [hzeroLeft, hhighZero, show a - 1 - 1 = a - 2 by omega] at hemit
    simp only [Nat.zero_add, Nat.add_zero] at hemit
    have hvalue : nextColumns q L (a - 1) =
        q (a - 2) % 10 + (q (a - 2) + carry q (a - 2)) / 10 := by
      omega
    exact zero_flank_outer_scalar (q (a - 2)) (carry q (a - 2))
      (ha.2.2.1 (a - 2) (by omega)) hinputBit (by omega)

  have hrightOuter : q (b + 1) = 9 ∨ q (b + 1) = 18 := by
    have hsourceBit := carry_bounded q L ha.2.2.1 b (by omega)
    have hlowZero : carry q (b + 1) = 0 := by
      change (q b + carry q b) / 10 = 0
      rw [hzeroRight]
      omega
    have hback := (folded_carry_transition q L (b + 1)
      (by omega) ha.2.2.2.1).2
    have hhighBit := carry_bounded q L ha.2.2.1 (L - (b + 1)) (by omega)
    have hinputBit := carry_bounded q L ha.2.2.1
      (L - 1 - (b + 1)) (by omega)
    have hemit := next_overflow_pos q L (b + 1) ha hg (by omega) (by omega)
    rw [hlowZero, show b + 1 - 1 = b by omega, hzeroRight] at hemit
    simp only [Nat.zero_add, Nat.add_zero] at hemit
    have hvalue : nextColumns q L (b + 1) =
        q (b + 1) % 10 +
          (q (b + 1) + carry q (L - 1 - (b + 1))) / 10 := by
      omega
    exact zero_flank_outer_scalar (q (b + 1))
      (carry q (L - 1 - (b + 1)))
      (ha.2.2.1 (b + 1) (by omega)) hinputBit (by omega)
  exact ⟨hfarLeft, hfarRight, hleftOuter, hrightOuter⟩

#print axioms overflow_before_small_grammar_low_nine_double_context

end Direct196Nongrowth

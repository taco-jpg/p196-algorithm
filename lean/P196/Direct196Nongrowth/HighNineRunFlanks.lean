import P196.Direct196Nongrowth.LocalGrammar

/-! A long original nine-run with two high flanks cannot touch coefficient
eighteen when its actual overflowing successor satisfies the exact grammar.
Every index and carry belongs to the same complete original word. -/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Both high flanks of an original neutral run of length at least two are
at most seventeen. A flank eighteen would emit nine beside a zero interior;
the target grammar would force a neighboring output to zero although its
actual digit contributed by eighteen is at least eight. -/
theorem overflow_before_small_grammar_high_nine_run_flanks
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hsize : a + 1 < b)
    (hhigh : 10 ≤ q (a - 1) ∧ 10 ≤ q b) :
    q (a - 1) ≤ 17 ∧ q b ≤ 17 := by
  have hab := hr.1
  have hbL := hr.2.1
  have hpBound := ha.2.2.1 (a - 1) (by omega)
  have htBound := ha.2.2.1 b hbr
  have hkp : kap (q (a - 1)) = 1 := if_pos hhigh.1
  have hkt : kap (q b) = 1 := if_pos hhigh.2
  have hrun := nine_run_overflow q L a b ha hab hbL hr.2.2.1 hg
  obtain ⟨hcarryLeft, hcarryRight⟩ := nine_flank_carries q L a b ha hr hal hbr
  rw [hcarryLeft, hcarryRight, hkp, hkt] at hrun
  change Band (nextColumns q L) (a + 1) b 0 at hrun
  obtain ⟨hleft, hright⟩ := nine_overflow_boundaries q L a b ha hr hal hbr hg
  rw [hkp, hkt] at hleft hright
  constructor
  · apply Classical.byContradiction
    intro hlarge
    have heighteen : q (a - 1) = 18 := by omega
    have hnine : nextColumns q L a = 9 := by omega
    have hzero := hrun (a + 1) (Nat.le_refl _) hsize
    have hlocal := hgrammar.2.2 a hal (by omega) hnine
    have hprevZero : nextColumns q L (a - 1) = 0 := by
      rcases hlocal with hzeros | hhighs
      · exact hzeros.1
      · omega
    by_cases hfirst : a - 1 = 0
    · rw [hfirst] at hprevZero
      have hhead := hgrammar.1
      omega
    · have hc := carry_bounded q L ha.2.2.1 (a - 1) (by omega)
      have hemit := next_overflow_pos q L (a - 1) ha hg (by omega) (by omega)
      rw [heighteen] at hemit
      omega
  · apply Classical.byContradiction
    intro hlarge
    have heighteen : q b = 18 := by omega
    have hnine : nextColumns q L b = 9 := by omega
    have hzero := hrun (b - 1) (by omega) (by omega)
    have hlocal := hgrammar.2.2 b (by omega) (by omega) hnine
    have hnextZero : nextColumns q L (b + 1) = 0 := by
      rcases hlocal with hzeros | hhighs
      · exact hzeros.2
      · omega
    by_cases hlast : b + 1 = L
    · rw [hlast] at hnextZero
      have hphysical := next_overflow_top q L ha hg
      omega
    · have hc := carry_bounded q L ha.2.2.1 (L - (b + 1)) (by omega)
      have hemit := next_overflow_pos q L (b + 1) ha hg (by omega) (by omega)
      rw [show b + 1 - 1 = b by omega, heighteen] at hemit
      omega

#print axioms overflow_before_small_grammar_high_nine_run_flanks

end Direct196Nongrowth

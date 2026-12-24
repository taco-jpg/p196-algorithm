import P196.Direct196Nongrowth.SourceNineRuns
import P196.Direct196Nongrowth.HighNineRunFlanks

/-!
# Boundary constraints at original internal nine-runs

All hypotheses concern the same complete admissible original word, its
actual overflow, and the local grammar of its complete actual successor.
The accepted run-length exclusions are used directly.

Opposite source flank classes have total coefficient at most eighteen.
Two high source flanks are eighteen simultaneously. Consequently an
internal nine-run touching eighteen is a singleton with flank pair
(18,0), (0,18), or (18,18).

This is an inactive source draft, outside the accepted twenty-module
packet. No original196 orbit-entry or avoidance assertion is made.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Opposite source flanks first force a singleton by the accepted theorem.
Its two shifted successor boundaries are adjacent nonnine coefficients;
their exact base-sum bound forces the original flank sum to be at most
eighteen. The carry classes are those of the actual original word. -/
theorem overflow_before_small_grammar_opposite_nine_sum
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hop : kap (q (a - 1)) + kap (q b) = 1) :
    q (a - 1) + q b ≤ 18 := by
  have hab := hr.1
  have hpBound := ha.2.2.1 (a - 1) (by omega)
  have htBound := ha.2.2.1 b hbr
  have hsingle :=
    overflow_before_small_grammar_opposite_nine_singleton
      q L a b ha hg hgrammar hr hal hbr hop
  have hind : b - 1 = a := by omega
  obtain ⟨hleft, hright⟩ :=
    nine_overflow_boundaries q L a b ha hr hal hbr hg
  by_cases hhigh : 10 ≤ q (a - 1)
  · have hkl : kap (q (a - 1)) = 1 := if_pos hhigh
    have hkr : kap (q b) = 0 := by omega
    rw [hkl, hkr] at hleft hright
    have hfirst : nextColumns q L a = q (a - 1) - 10 := by omega
    have hnext : nextColumns q L b = q b + 10 := by omega
    have hnonFirst : nextColumns q L (b - 1) ≠ 9 := by
      rw [hind, hfirst]
      omega
    have hnonNext : nextColumns q L b ≠ 9 := by
      rw [hnext]
      omega
    have hadj := hgrammar.2.1 b (by omega) (by omega) hnonFirst hnonNext
    have hbaseFirst : base (nextColumns q L a) = q (a - 1) - 10 := by
      rw [hfirst]
      have hk : kap (q (a - 1) - 10) = 0 := if_neg (by omega)
      simp only [base, hk, Nat.mul_zero, Nat.sub_zero]
    have hbaseNext : base (nextColumns q L b) = q b + 1 := by
      rw [hnext]
      have hk : kap (q b + 10) = 1 := if_pos (by omega)
      simp only [base, hk, Nat.mul_one]
      omega
    rw [hind, hbaseFirst, hbaseNext] at hadj
    omega
  · have hkl : kap (q (a - 1)) = 0 := if_neg hhigh
    have hkr : kap (q b) = 1 := by omega
    rw [hkl, hkr] at hleft hright
    have hfirst : nextColumns q L a = q (a - 1) + 10 := by omega
    have hnext : nextColumns q L b = q b - 10 := by omega
    have hnonFirst : nextColumns q L (b - 1) ≠ 9 := by
      rw [hind, hfirst]
      omega
    have hnonNext : nextColumns q L b ≠ 9 := by
      rw [hnext]
      omega
    have hadj := hgrammar.2.1 b (by omega) (by omega) hnonFirst hnonNext
    have hbaseFirst : base (nextColumns q L a) = q (a - 1) + 1 := by
      rw [hfirst]
      have hk : kap (q (a - 1) + 10) = 1 := if_pos (by omega)
      simp only [base, hk, Nat.mul_one]
      omega
    have hbaseNext : base (nextColumns q L b) = q b - 10 := by
      rw [hnext]
      have hk : kap (q b - 10) = 0 := if_neg (by omega)
      simp only [base, hk, Nat.mul_zero, Nat.sub_zero]
    rw [hind, hbaseFirst, hbaseNext] at hadj
    omega

/-- The previously accepted long-run flank bound supplies the singleton
reduction whenever two high flanks include eighteen. -/
private theorem high_nine_eighteen_singleton
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hhigh : 10 ≤ q (a - 1) ∧ 10 ≤ q b)
    (hcontact : q (a - 1) = 18 ∨ q b = 18) :
    b = a + 1 := by
  have hab := hr.1
  by_cases hsingle : b = a + 1
  · exact hsingle
  · have hsize : a + 1 < b := by omega
    have hbounds := overflow_before_small_grammar_high_nine_run_flanks
      q L a b ha hg hgrammar hr hal hbr hsize hhigh
    rcases hcontact with hleft | hright <;> omega

/-- If both original flanks are high, either flank is eighteen exactly
when the other is. At the forced singleton, the boundary emitted by
eighteen is nine; the grammar excludes a neighboring value from one
through eight. -/
theorem overflow_before_small_grammar_high_nine_eighteen_iff
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hhigh : 10 ≤ q (a - 1) ∧ 10 ≤ q b) :
    q (a - 1) = 18 ↔ q b = 18 := by
  have hab := hr.1
  have hpBound := ha.2.2.1 (a - 1) (by omega)
  have htBound := ha.2.2.1 b hbr
  have hkl : kap (q (a - 1)) = 1 := if_pos hhigh.1
  have hkr : kap (q b) = 1 := if_pos hhigh.2
  obtain ⟨hleft, hright⟩ :=
    nine_overflow_boundaries q L a b ha hr hal hbr hg
  rw [hkl, hkr] at hleft hright
  have hleftValue : nextColumns q L a = q (a - 1) - 9 := by omega
  have hrightValue : nextColumns q L b = q b - 9 := by omega
  constructor
  · intro heighteen
    have hsingle := high_nine_eighteen_singleton
      q L a b ha hg hgrammar hr hal hbr hhigh (Or.inl heighteen)
    have hnine : nextColumns q L a = 9 := by omega
    have hlocal := hgrammar.2.2 a hal (by omega) hnine
    rw [← hsingle, hrightValue] at hlocal
    rcases hlocal with hzeros | hhighs <;> omega
  · intro heighteen
    have hsingle := high_nine_eighteen_singleton
      q L a b ha hg hgrammar hr hal hbr hhigh (Or.inr heighteen)
    have hnine : nextColumns q L b = 9 := by omega
    have hlocal := hgrammar.2.2 b (by omega) (by omega) hnine
    rw [show b - 1 = a by omega, hleftValue] at hlocal
    rcases hlocal with hzeros | hhighs <;> omega

/-- The only possible internal contacts between eighteen and a maximal
nine-run have one source nine and flank pair (18,0), (0,18), or (18,18).
These are necessary contacts of the complete actual history, not an
assertion that arbitrary surrounding words realize such a history. -/
theorem overflow_before_small_grammar_eighteen_nine_contact
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hcontact : q (a - 1) = 18 ∨ q b = 18) :
    b = a + 1 ∧
      ((q (a - 1) = 18 ∧ q b = 0) ∨
       (q (a - 1) = 0 ∧ q b = 18) ∨
       (q (a - 1) = 18 ∧ q b = 18)) := by
  by_cases hl : 10 ≤ q (a - 1)
  · by_cases hh : 10 ≤ q b
    · have hhigh : 10 ≤ q (a - 1) ∧ 10 ≤ q b := ⟨hl, hh⟩
      have hiff := overflow_before_small_grammar_high_nine_eighteen_iff
        q L a b ha hg hgrammar hr hal hbr hhigh
      have hpair : q (a - 1) = 18 ∧ q b = 18 := by
        rcases hcontact with hleft | hright
        · exact ⟨hleft, hiff.mp hleft⟩
        · exact ⟨hiff.mpr hright, hright⟩
      have hsingle := high_nine_eighteen_singleton
        q L a b ha hg hgrammar hr hal hbr hhigh hcontact
      exact ⟨hsingle, Or.inr (Or.inr hpair)⟩
    · have hkl : kap (q (a - 1)) = 1 := if_pos hl
      have hkr : kap (q b) = 0 := if_neg hh
      have hop : kap (q (a - 1)) + kap (q b) = 1 := by
        rw [hkl, hkr]
      have hsum := overflow_before_small_grammar_opposite_nine_sum
        q L a b ha hg hgrammar hr hal hbr hop
      have hsingle := overflow_before_small_grammar_opposite_nine_singleton
        q L a b ha hg hgrammar hr hal hbr hop
      have hpair : q (a - 1) = 18 ∧ q b = 0 := by
        rcases hcontact with hleft | hright <;> omega
      exact ⟨hsingle, Or.inl hpair⟩
  · have hh : 10 ≤ q b := by
      rcases hcontact with hleft | hright <;> omega
    have hkl : kap (q (a - 1)) = 0 := if_neg hl
    have hkr : kap (q b) = 1 := if_pos hh
    have hop : kap (q (a - 1)) + kap (q b) = 1 := by
      rw [hkl, hkr]
    have hsum := overflow_before_small_grammar_opposite_nine_sum
      q L a b ha hg hgrammar hr hal hbr hop
    have hsingle := overflow_before_small_grammar_opposite_nine_singleton
      q L a b ha hg hgrammar hr hal hbr hop
    have hpair : q (a - 1) = 0 ∧ q b = 18 := by
      rcases hcontact with hleft | hright <;> omega
    exact ⟨hsingle, Or.inr (Or.inl hpair)⟩

#print axioms overflow_before_small_grammar_opposite_nine_sum
#print axioms overflow_before_small_grammar_high_nine_eighteen_iff
#print axioms overflow_before_small_grammar_eighteen_nine_contact

end Direct196Nongrowth

import P196.Direct196Nongrowth.LocalGrammar

/-!
# Source nine-runs before a 110 terminal-palindrome grammar

The assumptions retain the original complete admissible coefficient word,
its actual first overflow, and the complete local grammar of its actual
successor. All entering carries come from the original word.

An internal maximal nine-run with opposite flank classes is a singleton.
With two low flanks its length is at most two; a length-two run has zero
on both source flanks.
-/

namespace Direct196Nongrowth

set_option Elab.async false
set_option maxHeartbeats 2000000

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

/-- Opposite source flank classes cannot leave a nonempty neutral
descendant inside the complete successor grammar. -/
theorem overflow_before_small_grammar_opposite_nine_singleton
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hop : kap (q (a - 1)) + kap (q b) = 1) :
    b = a + 1 := by
  have hab := hr.1
  apply Classical.byContradiction
  intro hne
  have hsize : a + 1 < b := by omega
  have hwidth : nextWidth q L = L + 1 := by
    simp [nextWidth, hg]
  have hnext := NormalizationBridge.admissible_next q L ha
  rw [hwidth] at hnext
  have hmixed := (mixed_iff_local (nextColumns q L) (L + 1) hnext).2 hgrammar
  obtain ⟨hdesc, _, _, hclasses, _⟩ :=
    nine_opposite_overflow q L a b ha hr hal hbr hsize hop hg
  rw [hwidth] at hdesc
  have hflanks := hmixed.2.2 (a + 1) b hdesc
  rw [show a + 1 - 1 = a by omega] at hflanks
  rcases hflanks with ⟨hl, hh⟩ | ⟨_, hl, hh⟩
  · have hkl : kap (nextColumns q L a) = 1 := if_pos hl
    have hkh : kap (nextColumns q L b) = 1 := if_pos hh
    rw [hkl, hkh] at hclasses
    omega
  · rw [hl, hh] at hclasses
    simp [kap] at hclasses

/-- Low/low source flanks determine both actual entering carries, every
interior descendant coefficient, and both physical boundary coefficients. -/
private theorem low_nine_successor_data
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hl : q (a - 1) < 9) (hh : q b < 9) :
    Band (nextColumns q L) (a + 1) b 18 ∧
      nextColumns q L a = q (a - 1) + 9 ∧
      nextColumns q L b = q b + 9 := by
  have hkl : kap (q (a - 1)) = 0 := if_neg (by omega)
  have hkh : kap (q b) = 0 := if_neg (by omega)
  obtain ⟨hcl, hch⟩ := nine_flank_carries q L a b ha hr hal hbr
  have hband := nine_run_overflow q L a b ha hr.1 hr.2.1 hr.2.2.1 hg
  rw [hcl, hch, hkl, hkh] at hband
  have heighteen : Band (nextColumns q L) (a + 1) b 18 := by
    simpa using hband
  obtain ⟨hleft, hright⟩ := nine_overflow_boundaries q L a b ha hr hal hbr hg
  rw [hkl, hkh] at hleft hright
  refine ⟨heighteen, ?_, ?_⟩ <;> omega

/-- Two low source flanks allow at most two consecutive source nines. -/
theorem overflow_before_small_grammar_low_nine_length
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hl : q (a - 1) < 9) (hh : q b < 9) :
    b ≤ a + 2 := by
  obtain ⟨hband, _, _⟩ := low_nine_successor_data q L a b ha hg hr hal hbr hl hh
  apply Classical.byContradiction
  intro hne
  have hsize : a + 2 < b := by omega
  have hfirst := hband (a + 1) (by omega) (by omega)
  have hsecond := hband (a + 2) (by omega) hsize
  have hind : a + 2 - 1 = a + 1 := by omega
  have hnonLeft : nextColumns q L (a + 2 - 1) ≠ 9 := by
    simpa only [hind, hfirst] using (by decide : (18 : Nat) ≠ 9)
  have hnonRight : nextColumns q L (a + 2) ≠ 9 := by omega
  have hadj := hgrammar.2.1 (a + 2) (by omega) (by omega) hnonLeft hnonRight
  have hb18 : base 18 = 9 := by decide
  simp only [hind, hfirst, hsecond, hb18] at hadj
  omega

/-- A length-two source nine-run with low flanks forces both source
flanks to vanish; the conclusion uses the actual shifted boundary values. -/
theorem overflow_before_small_grammar_low_nine_double_zero
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hl : q (a - 1) < 9) (hh : q b < 9) (hlen : b = a + 2) :
    q (a - 1) = 0 ∧ q b = 0 := by
  obtain ⟨hband, hleft, hright⟩ :=
    low_nine_successor_data q L a b ha hg hr hal hbr hl hh
  have hfirst := hband (a + 1) (by omega) (by omega)
  have hlast := hband (b - 1) (by omega) (by omega)
  have hb18 : base 18 = 9 := by decide
  constructor
  · apply Classical.byContradiction
    intro hne
    have hhigh : 10 ≤ nextColumns q L a := by omega
    have hnon : nextColumns q L a ≠ 9 := by omega
    have hind : a + 1 - 1 = a := by omega
    have hadj := hgrammar.2.1 (a + 1) (by omega) (by omega)
      (by simpa only [hind] using hnon) (by omega)
    have hk : kap (nextColumns q L a) = 1 := if_pos hhigh
    have hb : base (nextColumns q L a) = nextColumns q L a - 9 := by
      simp only [base, hk, Nat.mul_one]
    simp only [hind, hfirst, hb, hb18] at hadj
    omega
  · apply Classical.byContradiction
    intro hne
    have hhigh : 10 ≤ nextColumns q L b := by omega
    have hnon : nextColumns q L b ≠ 9 := by omega
    have hadj := hgrammar.2.1 b (by omega) (by omega) (by omega) hnon
    have hk : kap (nextColumns q L b) = 1 := if_pos hhigh
    have hb : base (nextColumns q L b) = nextColumns q L b - 9 := by
      simp only [base, hk, Nat.mul_one]
    simp only [hlast, hb, hb18] at hadj
    omega

#print axioms overflow_before_small_grammar_opposite_nine_singleton
#print axioms overflow_before_small_grammar_low_nine_length
#print axioms overflow_before_small_grammar_low_nine_double_zero

end Direct196Nongrowth

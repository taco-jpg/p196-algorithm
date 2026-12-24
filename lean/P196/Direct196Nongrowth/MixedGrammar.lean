import P196.Direct196Nongrowth.NineRunNecessary
import P196.Direct196Nongrowth.NineRunSufficient
import P196.PaperBandBudgets.Reset
import P196.PaperBandBudgets.Budget

/-! Exact mixed low/high/neutral source language for an overflowing
transition whose complete successor pair word is bounded by nine. -/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

/-- The original complete word and all its maximal neutral runs are retained.
No fixed bound is imposed on the word or run lengths. -/
def MixedSmallGrammar (q : Nat → Nat) (L : Nat) : Prop :=
  10 ≤ q 0 ∧
  (∀ i, 0 < i → i < L → q (i - 1) ≠ 9 → q i ≠ 9 →
    base (q (i - 1)) + base (q i) ≤ 9) ∧
  (∀ a b, MaximalRun q L 9 a b →
    (10 ≤ q (a - 1) ∧ 10 ≤ q b) ∨
      (b = a + 1 ∧ q (a - 1) = 0 ∧ q b = 0))

/-- Only the two source coefficients touching this output must differ
from nine; the rest of the complete source is unrestricted. -/
theorem overflow_reset_pair (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hi : 0 < i) (hj : i < L)
    (hprev : q (i - 1) ≠ 9) (hcur : q i ≠ 9) :
    nextColumns q L i = base (q (i - 1)) + base (q i) := by
  have hl := carry_reset q L (q (i - 1)) (i - 1) ha
    (by omega) rfl hprev
  rw [show i - 1 + 1 = i by omega] at hl
  have hr := carry_reset q L (q i) (L - 1 - i) ha (by omega)
    (ha.2.2.2.1 i hj).symm hcur
  rw [show L - 1 - i + 1 = L - i by omega] at hr
  rw [next_overflow_pos q L i ha hg hi hj, hl, hr,
    reset_adjacent_balance (q i) (q (i - 1))
      (ha.2.2.1 i hj) (ha.2.2.1 _ (by omega)) hcur hprev]
  omega

theorem small_overflow_head (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hsmall : ∀ i, i < L + 1 → nextColumns q L i ≤ 9) :
    10 ≤ q 0 := by
  have hL := ha.1
  have hb := ha.2.2.1 0 hL
  have hc := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have ht := carry_top q L ha
  rw [hg] at ht
  have hs := hsmall 0 (by omega)
  rw [next_overflow_zero q L ha hg] at hs
  omega

theorem nine_run_internal_of_high_head (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hhead : 10 ≤ q 0)
    (hr : MaximalRun q L 9 a b) : 0 < a ∧ b < L := by
  have hab := hr.1
  have hbL := hr.2.1
  have hleft : 0 < a := by
    apply Classical.byContradiction
    intro hn
    have ha0 : a = 0 := by omega
    have hv := hr.2.2.1 0 (by omega) (by omega)
    omega
  have hright : b < L := by
    apply Classical.byContradiction
    intro hn
    have hb : b = L := by omega
    have hv := hr.2.2.1 (L - 1) (by omega) (by omega)
    have hs := ha.2.2.2.1 0 ha.1
    simp only [Nat.sub_zero] at hs
    omega
  exact ⟨hleft, hright⟩

/-- Complete mixed-source characterization with both physical endpoints,
singleton neutral runs, and arbitrary finite widths. -/
theorem overflow_small_iff (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1) :
    (∀ i, i < L + 1 → nextColumns q L i ≤ 9) ↔
      MixedSmallGrammar q L := by
  constructor
  · intro hsmall
    have hhead := small_overflow_head q L ha hg hsmall
    refine ⟨hhead, ?_, ?_⟩
    · intro i hi hj hprev hcur
      have hs := hsmall i (by omega)
      rwa [overflow_reset_pair q L i ha hg hi hj hprev hcur] at hs
    · intro a b hr
      obtain ⟨hal, hbr⟩ := nine_run_internal_of_high_head q L a b ha hhead hr
      exact overflow_small_nine_run_necessary q L a b ha hg hsmall hr hal hbr
  · rintro ⟨hhead, hadj, hruns⟩ i hi
    have hb := ha.2.2.1 0 ha.1
    by_cases hz : i = 0
    · subst i
      rw [next_overflow_zero q L ha hg]
      omega
    · by_cases ht : i = L
      · subst i
        rw [next_overflow_top q L ha hg]
        omega
      · have hip : 0 < i := by omega
        have hiL : i < L := by omega
        by_cases hcur : q i = 9
        · obtain ⟨a, b, hr, hai, hib⟩ := maximal_run_exists q L 9 i hiL hcur
          obtain ⟨hal, hbr⟩ := nine_run_internal_of_high_head q L a b ha hhead hr
          exact nine_run_sufficient q L a b ha hr hal hbr hg
            (hruns a b hr) i hai (by omega)
        · by_cases hprev : q (i - 1) = 9
          · obtain ⟨a, b, hr, hai, hib⟩ :=
              maximal_run_exists q L 9 (i - 1) (by omega) hprev
            obtain ⟨hal, hbr⟩ := nine_run_internal_of_high_head q L a b ha hhead hr
            exact nine_run_sufficient q L a b ha hr hal hbr hg
              (hruns a b hr) i (by omega) (by omega)
          · rw [overflow_reset_pair q L i ha hg hip hiL hprev hcur]
            exact hadj i hip hiL hprev hcur

#print axioms overflow_reset_pair
#print axioms small_overflow_head
#print axioms nine_run_internal_of_high_head
#print axioms overflow_small_iff

end Direct196Nongrowth

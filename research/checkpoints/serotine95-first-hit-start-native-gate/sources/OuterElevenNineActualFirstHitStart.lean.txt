import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineActualFirstHitStart

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

/-!
The actual canonical start is at t-9, while t is the source immediately
before the first palindrome t+1. An all-low start would give a palindrome
at t-8. This adapter requires actual alignment plus global firstness.
It introduces no entrance assertion for the nine-step branch.
-/

theorem actual_first_hit_nine_step_start_high
    (t : Nat) (s d : Nat → Nat) (L : Nat)
    (ht : 9 ≤ t)
    (hcan : Canonical (orbit 196 (t - 9)) d L)
    (hrep : ∀ i, i < L → columnSum d L i = s i)
    (hfirst : ∀ r, r ≤ t → ¬ Palindrome (orbit 196 r)) :
    ∃ i, i < L ∧ 10 ≤ s i := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hlow : ∀ i, i < L → s i ≤ 9 := by
    intro i hi
    have hnot : ¬ 10 ≤ s i := by
      intro hhigh
      exact hnone ⟨i, hi, hhigh⟩
    omega
  have hp : Palindrome (orbit (orbit 196 (t - 9)) 1) :=
    OverflowCarryNormalization.iterPairs_low_palindrome
      (orbit 196 (t - 9)) d s L 0 hcan hrep hlow
  have hp' : Palindrome (orbit 196 (t - 9 + 1)) := by
    rw [LychrelCertificates.orbit_add]
    exact hp
  exact hfirst (t - 9 + 1) (by omega) hp'

theorem actual_first_hit_nine_step_prior_rows_high
    (t : Nat) (s d : Nat → Nat) (L : Nat)
    (ht : 9 ≤ t)
    (hcan : Canonical (orbit 196 (t - 9)) d L)
    (hrep : ∀ i, i < L → columnSum d L i = s i)
    (hfirst : ∀ r, r ≤ t → ¬ Palindrome (orbit 196 r)) :
    ∀ j : Nat, j < 9 →
      ∃ i, i < (iterPairs s L j).1 ∧ 10 ≤ (iterPairs s L j).2 i := by
  intro j hj
  classical
  apply Classical.byContradiction
  intro hnone
  have hlow : ∀ i, i < (iterPairs s L j).1 →
      (iterPairs s L j).2 i ≤ 9 := by
    intro i hi
    have hnot : ¬ 10 ≤ (iterPairs s L j).2 i := by
      intro hhigh
      exact hnone ⟨i, hi, hhigh⟩
    omega
  have hp : Palindrome (orbit (orbit 196 (t - 9)) (j + 1)) :=
    OverflowCarryNormalization.iterPairs_low_palindrome
      (orbit 196 (t - 9)) d s L j hcan hrep hlow
  have hp' : Palindrome (orbit 196 (t - 9 + (j + 1))) := by
    rw [LychrelCertificates.orbit_add]
    exact hp
  exact hfirst (t - 9 + (j + 1)) (by omega) hp'

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineActualFirstHitStart.actual_first_hit_nine_step_start_high
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineActualFirstHitStart.actual_first_hit_nine_step_prior_rows_high

end P196.Actual196NongrowthAdjacency.OuterElevenNineActualFirstHitStart

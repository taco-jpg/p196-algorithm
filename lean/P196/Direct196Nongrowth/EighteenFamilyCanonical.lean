import P196.Direct196Nongrowth.Canonical
import P196.Direct196Nongrowth.EighteenFamily

/-! Ordinary decimal realizations of the sharp second-coefficient family.
The first two actual additions overflow and have nonpalindromic outputs;
the third ordinary output is palindromic. No196 membership is asserted. -/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
  OverflowCarryNormalization Lychrel196

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Every canonical realization of this exact complete paired word has the
stated two actual overflow bits and three ordinary output properties. -/
theorem eighteenSource_three_outputs (n : Nat) (d : Nat → Nat) (k : Nat)
    (hk : 1 ≤ k) (hcan : Canonical n d (k + 4))
    (hrep : ∀ i, i < k + 4 → columnSum d (k + 4) i = eighteenSource k i) :
    carry (eighteenSource k) (k + 4) = 1 ∧
      carry (nextColumns (eighteenSource k) (k + 4)) ((k + 4) + 1) = 1 ∧
      ¬ Palindrome (orbit n 1) ∧ ¬ Palindrome (orbit n 2) ∧
      Palindrome (orbit n 3) := by
  have hover := eighteenSource_overflow k hk
  have hq0 : eighteenSource k 0 = 9 := by simp [eighteenSource]
  have hq1 : eighteenSource k 1 = 18 := by
    have h0 : ¬ (1 = 0 ∨ 1 = k + 3) := by omega
    simp [eighteenSource, h0]
  have hfirst : ¬ Palindrome (orbit n 1) := by
    intro hpal
    change Palindrome (step n) at hpal
    rw [← hcan.2.2.2] at hpal
    rcases (step_palindrome_iff d (k + 4) hcan.1 hcan.2.1 hcan.2.2.1).mp hpal with
      hsmall | hspecial
    · have hbad := hsmall 1 (by omega)
      rw [hrep 1 (by omega), hq1] at hbad
      omega
    · have hbad := hspecial.1
      rw [hrep 0 (by omega), hq0] at hbad
      omega
  have hsecond : ¬ Palindrome (orbit n 2) := by
    intro hpal
    have hg := (canonical_second_palindrome_iff_local n d (eighteenSource k)
      (k + 4) hcan hrep hover).mp hpal
    have hhead := hg.1
    rw [hq0] at hhead
    omega
  obtain ⟨e, he, her⟩ := iterPairs_representation n d (eighteenSource k)
    (k + 4) 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth (eighteenSource k) (k + 4)) at he
  change ∀ i, i < nextWidth (eighteenSource k) (k + 4) →
    columnSum e (nextWidth (eighteenSource k) (k + 4)) i =
      nextColumns (eighteenSource k) (k + 4) i at her
  have hw : nextWidth (eighteenSource k) (k + 4) = (k + 4) + 1 := by
    simp only [nextWidth, hover, Nat.one_ne_zero, if_false]
  rw [hw] at he her
  have htail := (canonical_overflow_second_palindrome_iff_local (orbit n 1) e
    (nextColumns (eighteenSource k) (k + 4)) ((k + 4) + 1) he her).mpr
      (eighteenSource_grammar k hk)
  refine ⟨hover, htail.1, hfirst, hsecond, ?_⟩
  simpa only [← LychrelCertificates.orbit_add] using htail.2

/-- There is no finite width bound beyond which the sharp q(1)=18 family
ceases to have a palindromic third ordinary output. The source is canonical;
the two earlier outputs are explicitly nonpalindromic. -/
theorem arbitrarily_wide_eighteen_three_step_palindromes (B : Nat) :
    ∃ k n d, 1 ≤ k ∧ B ≤ k + 4 ∧ 0 < n ∧ Canonical n d (k + 4) ∧
      (∀ i, i < k + 4 → columnSum d (k + 4) i = eighteenSource k i) ∧
      carry (eighteenSource k) (k + 4) = 1 ∧
      carry (nextColumns (eighteenSource k) (k + 4)) ((k + 4) + 1) = 1 ∧
      ¬ Palindrome (orbit n 1) ∧ ¬ Palindrome (orbit n 2) ∧
      Palindrome (orbit n 3) := by
  obtain ⟨n, d, hn, hcan, hrep⟩ := eighteenSource_realizable (B + 1) (by omega)
  exact ⟨B + 1, n, d, by omega, by omega, hn, hcan, hrep,
    eighteenSource_three_outputs n d (B + 1) (by omega) hcan hrep⟩

#print axioms eighteenSource_three_outputs
#print axioms arbitrarily_wide_eighteen_three_step_palindromes

end Direct196Nongrowth

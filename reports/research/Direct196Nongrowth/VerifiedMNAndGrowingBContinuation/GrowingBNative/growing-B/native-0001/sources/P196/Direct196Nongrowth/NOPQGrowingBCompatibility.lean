import P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar
import P196.Direct196Nongrowth.NOPQRetainedBCompatibility
import P196.Direct196Nongrowth.FirstJSixColumnImmediateQCuts

/-! New SAME-row growing-Q consequence. The old N/O/P compatibility is retained.
All table facts below are implications over already saved pairs. No inverse
search, rank propagation, global occurrence, or original8 compilation is used. -/
namespace P196.Direct196Nongrowth.NOPQGrowingBCompatibility
open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Direct196Nongrowth.NOPQMixedSixthProfiles
open P196.Direct196Nongrowth.NOPQRetainedBCompatibility
open P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Reuses the accepted offset-ten scalar. A matched previous zero/nine
inlet can emit a value at least ten only in its zero phase. -/
theorem matched_zero_nine_high_output
    (q : Nat → Nat) (N i h : Nat) (hq : Admissible N q)
    (hi0 : 0 < i) (hi : i < N) (hg : carry q N = 1)
    (hPrevious : q (i - 1) = 9 * h)
    (hLow : carry q i = h)
    (hBackPrevious : carry q (N - i + 1) = h)
    (hHigh : 10 ≤ nextColumns q N i) :
    h = 0 ∧ q i = 9 ∧ nextColumns q N i = 10 ∧
    carry q (i + 1) = 0 ∧ carry q (N - i) = 1 ∧
    carry q (N - 1 - i) = 1 := by
  have hBackBit := carry_bounded q N hq.2.2.1 (N - i) (by omega)
  have hAfterBit := carry_bounded q N hq.2.2.1 (N - 1 - i) (by omega)
  have hOutput := output_bounded q i
  have hColumn := column_equation q i
  rw [hLow] at hColumn
  have hGrowth := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  rw [hPrevious, hLow, hBackPrevious] at hGrowth
  have hBalance : nextColumns q N i + h = output q i + carry q (N - i) := by
    omega
  have hTen : nextColumns q N i = 10 := by omega
  have hFold := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have hBackLow : 10 * carry q (N - i) ≤ q i + carry q (N - 1 - i) := by
    omega
  have hBackHigh : q i + carry q (N - 1 - i) ≤ 10 * carry q (N - i) + 9 := by
    omega
  have hNormalized : 11 + 10 * carry q (i + 1) = q i + 1 + carry q (N - i) := by
    omega
  have hScalar := one_eleven_scalar
    (q i) (carry q (N - i)) (carry q (N - 1 - i))
    (carry q (i + 1)) h (output q i)
    (hq.2.2.1 i hi) hBackBit hAfterBit hBackLow hBackHigh
    hNormalized hColumn hOutput
  exact ⟨hScalar.1, hScalar.2.1, hTen, hScalar.2.2.1,
    hScalar.2.2.2.1, hScalar.2.2.2.2⟩

private theorem checked_B_Q_shapes :
    Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs.all
      (fun z => decide (z.1 = [8,14,13,9,4,2] →
        z.2.headD 0 = 4 ∨
        ((z.2.getD 4 0 = 2 ∧ z.2.getD 5 0 = 0) ∨
         (z.2.getD 4 0 = 11 ∧
           (z.2.getD 5 0 = 0 ∨ z.2.getD 5 0 = 9))))) = true := by
  decide +kernel

private theorem retained_B_Q_values
    (p q : List Nat)
    (hPair : (p,q) ∈ Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs)
    (hB : p = [8,14,13,9,4,2]) :
    q.headD 0 = 4 ∨
      ((q.getD 4 0 = 2 ∧ q.getD 5 0 = 0) ∨
       (q.getD 4 0 = 11 ∧ (q.getD 5 0 = 0 ∨ q.getD 5 0 = 9))) := by
  exact (of_decide_eq_true
    ((List.all_eq_true.mp checked_B_Q_shapes) (p,q) hPair)) hB

private theorem profiles_lower
    (p o n b c : Nat) (h : NineProfiles p o n b c) : 10 ≤ p := by
  rcases h with h | h | h | h | h | h | h | h | h <;> omega

private theorem profiles_at_ten
    (p o n b c : Nat) (h : NineProfiles p o n b c) (hp : p = 10) :
    c = 0 ∧ o = b ∧ n = 5 + b := by
  rcases h with h | h | h | h | h | h | h | h | h <;> omega

/-- The supplied Q is the SAME predecessor of the retained B row. The complete
old N/O/P profile remains a conjunct. Growing Q eliminates every B prefix with
Q5 = 9 and reduces the nine local N/O/P profiles to two correlated cases.
No reflected carry after Q7 or after O7 is assigned. -/
theorem retained_B_growing_Q_sixth_profiles
    (q p o n m : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hp : Admissible (N + 1) p)
    (ho : Admissible (N + 1) o) (hn : Admissible (N + 2) n)
    (hN : 6 < N)
    (hQGrow : carry q N = 1) (hPZero : carry p (N + 1) = 0)
    (hOGrow : carry o (N + 1) = 1) (hNZero : carry n (N + 2) = 0)
    (hQP : ∀ i, i < N + 1 → nextColumns q N i = p i)
    (hPO : ∀ i, i < N + 1 → nextColumns p (N + 1) i = o i)
    (hON : ∀ i, i < N + 2 → nextColumns o (N + 1) i = n i)
    (hNM : ∀ i, i < N + 2 → nextColumns n (N + 2) i = m i)
    (hPQ : (wordPrefix p 6, wordPrefix q 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs)
    (hOP : (wordPrefix o 6, wordPrefix p 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs)
    (hNO : (wordPrefix n 6, wordPrefix o 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs)
    (hMN : (wordPrefix m 6, wordPrefix n 6) ∈
      Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs)
    (hB : wordPrefix p 6 = [8,14,13,9,4,2]) :
    (carry p 7 = 1 ∧ carry o (N + 1 - 6) = carry o 7 ∧
      NineProfiles (p 6) (o 6) (n 6) (carry p (N + 1 - 7)) (carry o 7)) ∧
    q 5 = 0 ∧ q 6 = 9 ∧ carry q 6 = 0 ∧ carry q 7 = 0 ∧
    carry q (N - 5) = 0 ∧ carry q (N - 6) = 1 ∧
    carry q (N - 7) = 1 ∧ p 6 = 10 ∧ carry o 7 = 0 ∧
    carry o (N + 1 - 6) = 0 ∧
    o 6 = carry p (N + 1 - 7) ∧
    n 6 = 5 + carry p (N + 1 - 7) := by
  have hOld := retained_B_sixth_profiles p o n m (N + 1) hp ho hn
    (by omega) hPZero hOGrow hNZero hPO hON hNM hOP hNO hMN hB
  have hHigh : 10 ≤ p 6 := profiles_lower
    (p 6) (o 6) (n 6) (carry p (N + 1 - 7)) (carry o 7) hOld.2.2
  have hp0 : p 0 = 8 :=
    congrArg (fun w : List Nat => w.getD 0 0) hB
  have hp5 : p 5 = 2 :=
    congrArg (fun w : List Nat => w.getD 5 0) hB
  have hShapes := retained_B_Q_values (wordPrefix p 6) (wordPrefix q 6) hPQ hB
  have hNotFour : q 0 ≠ 4 := by
    intro hFour
    have hOuter := next_column_overflow_outer q N (by omega) hQGrow
    rw [hQP 0 (by omega), hp0, hFour] at hOuter
    omega
  have hValues : (q 4 = 2 ∧ q 5 = 0) ∨
      (q 4 = 11 ∧ (q 5 = 0 ∨ q 5 = 9)) := by
    change q 0 = 4 ∨
      ((q 4 = 2 ∧ q 5 = 0) ∨ (q 4 = 11 ∧ (q 5 = 0 ∨ q 5 = 9))) at hShapes
    exact hShapes.resolve_left hNotFour
  have hAfter5 : N - 1 - 5 = N - 6 := by omega
  have hBefore5 : N - 5 + 1 = N - 4 := by omega
  have hAfter4 : N - 1 - 4 = N - 5 := by omega
  have hZeroMatched : q 5 = 0 →
      q 5 = 9 * carry q 6 ∧ carry q (N - 5) = carry q 6 := by
    intro hZero
    have hBit := carry_bounded q N hq.2.2.1 5 (by omega)
    have hLow : carry q 6 = 0 := by
      change (q 5 + carry q 5) / 10 = 0
      rw [hZero]
      omega
    have hBackBit := carry_bounded q N hq.2.2.1 (N - 6) (by omega)
    have hFold := (folded_carry_transition q N 5 (by omega) hq.2.2.2.1).2
    rw [hZero, hAfter5] at hFold
    have hBack : carry q (N - 5) = 0 := by omega
    exact ⟨by rw [hZero, hLow], hBack.trans hLow.symm⟩
  have hMatched : q 5 = 9 * carry q 6 ∧
      carry q (N - 5) = carry q 6 := by
    rcases hValues with hTwo | hEleven
    · exact hZeroMatched hTwo.2
    · rcases hEleven.2 with hZero | hNine
      · exact hZeroMatched hZero
      · have hBit4 := carry_bounded q N hq.2.2.1 4 (by omega)
        have hLow5 : carry q 5 = 1 := by
          change (q 4 + carry q 4) / 10 = 1
          rw [hEleven.1]
          omega
        have hLow6 : carry q 6 = 1 := by
          change (q 5 + carry q 5) / 10 = 1
          rw [hNine, hLow5]
        have hBack5Bit := carry_bounded q N hq.2.2.1 (N - 5) (by omega)
        have hFold4 := (folded_carry_transition q N 4 (by omega) hq.2.2.2.1).2
        rw [hEleven.1, hAfter4] at hFold4
        have hBack4 : carry q (N - 4) = 1 := by omega
        have hGrowth5 := next_column_overflow_interior q N 5
          (by decide) (by omega) hq.2.2.2.1 hQGrow
        rw [hQP 5 (by omega), hp5, hLow6, hBefore5, hBack4,
          hNine, hEleven.1, hLow5] at hGrowth5
        have hBack5 : carry q (N - 5) = 1 := by omega
        exact ⟨by rw [hNine, hLow6], hBack5.trans hLow6.symm⟩
  have hBefore6 : N - 6 + 1 = N - 5 := by omega
  have hAfter6 : N - 1 - 6 = N - 7 := by omega
  have hQData := matched_zero_nine_high_output q N 6 (carry q 6) hq
    (by decide) hN hQGrow hMatched.1 rfl
    (by simpa only [hBefore6] using hMatched.2)
    (by rw [hQP 6 (by omega)]; exact hHigh)
  obtain ⟨hLow6, hQ6, hNextTen, hLow7, hBack6, hBack7⟩ := hQData
  have hQ5 : q 5 = 0 := by simpa only [hLow6, Nat.mul_zero] using hMatched.1
  have hBack5 : carry q (N - 5) = 0 := hMatched.2.trans hLow6
  have hP6 : p 6 = 10 := by
    simpa only [hQP 6 (by omega)] using hNextTen
  have hRows := profiles_at_ten
    (p 6) (o 6) (n 6) (carry p (N + 1 - 7)) (carry o 7) hOld.2.2 hP6
  exact ⟨hOld, hQ5, hQ6, hLow6, hLow7, hBack5, hBack6,
    by simpa only [hAfter6] using hBack7, hP6, hRows.1,
    hOld.2.1.trans hRows.1, hRows.2.1, hRows.2.2⟩

end P196.Direct196Nongrowth.NOPQGrowingBCompatibility

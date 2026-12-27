import P196.Foundations.LychrelDigitSums

/-!
Finite growing matched-nine ray obstruction. SOURCE_ONLY_UNCOMPILED. The ordinary finite hWalk pattern is adapted from GroupThreeShortCarryBridge d8e37d62; all fourteen inputs stay explicit. The new public endpoint ends at backCarry m N N=0. No extra axiom or unchecked computation.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

theorem growing_matched_nine_ray_impossible
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N + 1) k)
    (hGrow : carry m N = 1)
    (hMap : ∀ r, r < N → nextColumns m N r = k r)
    (hi : i < N)
    (hM : m i = 9) (hK : k i = 9)
    (hLow : carry m i = 0)
    (hBackM : backCarry m N i = 1)
    (hBackK : backCarry k (N + 1) i = 1) : False := by
  have hMBackNext : backCarry m N (i + 1) = 1 := by
    have hs := back_step m N i hm hi
    have hb := back_bit m N (i + 1) hm
    rw [hM, hBackM] at hs
    omega
  have hKBackNext : backCarry k (N + 1) (i + 1) = 1 := by
    have hs := back_step k (N + 1) i hk (by omega)
    have hb := back_bit k (N + 1) (i + 1) hk
    rw [hK, hBackK] at hs
    omega
  have hMLowNext : carry m (i + 1) = 0 := by
    simp only [carry, hM, hLow]
  have hWalk : ∀ n, i + 1 + n ≤ N →
      m (i + n) = 9 ∧ carry m (i + 1 + n) = 0 ∧
      backCarry m N (i + 1 + n) = 1 ∧
      backCarry k (N + 1) (i + 1 + n) = 1 := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact ⟨hM, hMLowNext, hMBackNext, hKBackNext⟩
    | succ n ih =>
      intro hn
      obtain ⟨hPrev, hLowAt, hBackAt, hKBackAt⟩ := ih (by omega)
      have hr : i + 1 + n < N := by omega
      have hPrevious : i + 1 + n - 1 = i + n := by omega
      have hNext : i + 1 + n + 1 = i + 1 + (n + 1) := by omega
      have hPreviousBack : backCarry m N (i + n) = 1 := by
        have hs := back_step m N (i + n) hm (by omega)
        have hIndex : i + n + 1 = i + 1 + n := by omega
        rw [hIndex, hPrev, hBackAt] at hs
        exact hs
      have hBalance := growing_balance m N (i + 1 + n) hm
        (by omega) hr hGrow
      rw [hMap (i + 1 + n) hr, hPrevious, hPrev, hLowAt,
        hBackAt, hPreviousBack] at hBalance
      have hColumn := column_equation m (i + 1 + n)
      rw [hLowAt] at hColumn
      have hOutput := output_bounded m (i + 1 + n)
      have hKValue : k (i + 1 + n) = output m (i + 1 + n) := by omega
      have hKColumn := back_column_equation k (N + 1) (i + 1 + n)
        hk.2.2.2.1 (by omega)
      have hKNextBit := back_bit k (N + 1) (i + 1 + n + 1) hk
      rw [hKBackAt] at hKColumn
      have hKNine : k (i + 1 + n) = 9 := by omega
      have hKNext : backCarry k (N + 1) (i + 1 + n + 1) = 1 := by omega
      have hBound := hm.2.2.1 (i + 1 + n) hr
      have hMNine : m (i + 1 + n) = 9 := by omega
      have hLowNext : carry m (i + 1 + n + 1) = 0 := by omega
      have hMNextBit := back_bit m N (i + 1 + n + 1) hm
      have hMStep := back_step m N (i + 1 + n) hm hr
      rw [hMNine, hBackAt] at hMStep
      have hBackNext : backCarry m N (i + 1 + n + 1) = 1 := by omega
      have hPrevIndex : i + (n + 1) = i + 1 + n := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hPrevIndex] using hMNine
      · simpa only [hNext] using hLowNext
      · simpa only [hNext] using hBackNext
      · simpa only [hNext] using hKNext
  have hFinal := (hWalk (N - (i + 1)) (by omega)).2.2.1
  have hFinalIndex : i + 1 + (N - (i + 1)) = N := by omega
  rw [hFinalIndex] at hFinal
  have hTerminal : backCarry m N N = 0 := by
    simp only [backCarry, Nat.sub_self, carry]
  omega

#print axioms growing_matched_nine_ray_impossible
end P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

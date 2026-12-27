import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GroupThreeShortCarryBridge

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem back_high (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hHigh : 10 ≤ q i) :
    backCarry q L i = 1 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have hb := back_bit q L i ha
  have ho := output_bounded q (L - 1 - i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

theorem growing_nine_zero_low_forces_next_back_zero
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 7 ≤ L)
    (hOuter : f 0 = 18) (hSix : f 6 = 9)
    (hLow : carry f 7 = 0) (hBack : backCarry f L 6 = 1) :
    backCarry (nextColumns f L) (L + 1) 7 = 0 := by
  let a := nextColumns f L
  have hFGrow : carry f L = 1 := by
    have he := back_high f L 0 hf (by omega) (by omega)
    simpa only [backCarry, Nat.sub_zero] using he
  have hWidth : nextWidth f L = L + 1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hAdmA : Admissible (L + 1) a := by
    have he := NormalizationBridge.admissible_next f L hf
    rw [hWidth] at he
    exact he
  have hBack7 : backCarry f L 7 = 1 := by
    have he := back_step f L 6 hf (by omega)
    have hb := back_bit f L 7 hf
    rw [hSix, hBack] at he
    omega
  change backCarry a (L + 1) 7 = 0
  by_cases hZero : backCarry a (L + 1) 7 = 0
  · exact hZero
  · have hOne : backCarry a (L + 1) 7 = 1 := by
      have hb := back_bit a (L + 1) 7 hAdmA
      omega
    have hWalk : ∀ n, 7 + n ≤ L →
        f (6 + n) = 9 ∧ carry f (7 + n) = 0 ∧
        backCarry f L (7 + n) = 1 ∧
        backCarry a (L + 1) (7 + n) = 1 := by
      intro n
      induction n with
      | zero =>
        intro hn
        exact ⟨hSix, hLow, hBack7, hOne⟩
      | succ n ih =>
        intro hn
        obtain ⟨hPrev, hLowAt, hBackAt, hABackAt⟩ := ih (by omega)
        have hi : 7 + n < L := by omega
        have hPrevious : 7 + n - 1 = 6 + n := by omega
        have hNext : 7 + n + 1 = 7 + (n + 1) := by omega
        have hPreviousBack : backCarry f L (6 + n) = 1 := by
          have he := back_step f L (6 + n) hf (by omega)
          have hIndex : 6 + n + 1 = 7 + n := by omega
          rw [hIndex, hPrev, hBackAt] at he
          exact he
        have hBalance := growing_balance f L (7 + n) hf (by omega) hi hFGrow
        rw [hPrevious, hPrev, hLowAt, hBackAt, hPreviousBack] at hBalance
        have hColumn := column_equation f (7 + n)
        rw [hLowAt] at hColumn
        have hOutput := output_bounded f (7 + n)
        have hAValue : a (7 + n) = output f (7 + n) := by
          change a (7 + n) + 10 * (carry f (7 + n + 1) + 1) =
            f (7 + n) + 9 + 0 + 1 at hBalance
          omega
        have hAColumn := back_column_equation a (L + 1) (7 + n)
          hAdmA.2.2.2.1 (by omega)
        have hANextBit := back_bit a (L + 1) (7 + n + 1) hAdmA
        rw [hABackAt] at hAColumn
        have hANine : a (7 + n) = 9 := by omega
        have hANext : backCarry a (L + 1) (7 + n + 1) = 1 := by omega
        have hBound := hf.2.2.1 (7 + n) hi
        have hFNine : f (7 + n) = 9 := by omega
        have hLowNext : carry f (7 + n + 1) = 0 := by omega
        have hFNextBit := back_bit f L (7 + n + 1) hf
        have hFStep := back_step f L (7 + n) hf hi
        rw [hFNine, hBackAt] at hFStep
        have hBackNext : backCarry f L (7 + n + 1) = 1 := by omega
        have hPrevIndex : 6 + (n + 1) = 7 + n := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [hPrevIndex] using hFNine
        · simpa only [hNext] using hLowNext
        · simpa only [hNext] using hBackNext
        · simpa only [hNext] using hANext
    have hFinal := (hWalk (L - 7) (by omega)).1
    have hFinalIndex : 6 + (L - 7) = L - 1 := by omega
    rw [hFinalIndex] at hFinal
    have hSym := hf.2.2.2.1 0 (by omega)
    simp only [Nat.sub_zero] at hSym
    exact False.elim ((by decide : (18 : Nat) ≠ 9)
      (hOuter.symm.trans (hSym.trans hFinal)))

#print axioms growing_nine_zero_low_forces_next_back_zero
end P196.Direct196Nongrowth.GroupThreeShortCarryBridge

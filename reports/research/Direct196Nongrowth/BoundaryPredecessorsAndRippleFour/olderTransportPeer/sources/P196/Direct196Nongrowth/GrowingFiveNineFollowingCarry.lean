import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
A current-column consequence for the SAME growing folded F row.
All reflected indices are explicit. No relation to the later U-row
reflected carry is asserted, and the F4=18 alternative is untouched. -/
namespace P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry
open DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem growing_five_nine_following_carry
    (f : Nat → Nat) (L r : Nat)
    (hf : Admissible L f) (hRoom : 5 ≤ L)
    (hGrow : carry f L = 1)
    (hThree : f 3 = 5) (hFour : f 4 = 9)
    (hNext : nextColumns f L 4 = r + 7) :
    7 ≤ r ∧ r ≤ 8 ∧
    carry f 4 = 0 ∧ carry f 5 = 0 ∧
    carry f (L - 3) = 0 ∧
    carry f (L - 4) = r - 7 ∧
    carry f (L - 5) = r - 7 := by
  have hC3 : carry f 3 ≤ 1 :=
    carry_bounded f L hf.2.2.1 3 (by omega)
  have hB4 : carry f (L - 4) ≤ 1 :=
    carry_bounded f L hf.2.2.1 (L - 4) (by omega)
  have hB5 : carry f (L - 5) ≤ 1 :=
    carry_bounded f L hf.2.2.1 (L - 5) (by omega)
  have hLow3 : output f 3 + 10 * carry f 4 = 5 + carry f 3 := by
    simpa only [hThree] using column_equation f 3
  have hLow4 : output f 4 + 10 * carry f 5 = 9 + carry f 4 := by
    simpa only [hFour] using column_equation f 4
  have hBack3 : output f (L - 1 - 3) + 10 * carry f (L - 3) =
      5 + carry f (L - 4) := by
    simpa only [DecimalZeroGap.backOutput, DecimalZeroGap.backCarry, hThree]
      using DecimalZeroGap.back_column_equation f L 3 hf.2.2.2.1 (by omega)
  have hBack4 : output f (L - 1 - 4) + 10 * carry f (L - 4) =
      9 + carry f (L - 5) := by
    simpa only [DecimalZeroGap.backOutput, DecimalZeroGap.backCarry, hFour]
      using DecimalZeroGap.back_column_equation f L 4 hf.2.2.2.1 (by omega)
  have hBackOutput : output f (L - 1 - 4) ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  have hC4 : carry f 4 = 0 := by omega
  have hC5 : carry f 5 = 0 := by omega
  have hB3 : carry f (L - 3) = 0 := by omega
  have hB45 : carry f (L - 4) = carry f (L - 5) := by omega
  have hIndex : L - 4 + 1 = L - 3 := by omega
  have hGrowth : nextColumns f L 4 +
      10 * (carry f 5 + carry f (L - 3)) =
      f 4 + f 3 + carry f 4 + carry f (L - 4) := by
    simpa only [hIndex] using
      next_column_overflow_interior f L 4 (by decide) (by omega)
        hf.2.2.2.1 hGrow
  have hR : r + 7 = 14 + carry f (L - 4) := by omega
  exact ⟨by omega, by omega, hC4, hC5, hB3, by omega, by omega⟩

#print axioms growing_five_nine_following_carry
end P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry

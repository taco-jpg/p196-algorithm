import Lean
import P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
The SAME older B->S edge of the G9/U3=13/G4=4 branch has
B4=2+9*backB4, ordinaryB5=backB4 and S5=11.
Reuse the accepted physical plus-nine balance at index5, then the
accepted interior balance at index6. No predecessor is selected. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenFourOlderSeventh

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "ExistingRepeatedElevenPlusNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
    `Actual196TwoFourteenOuterOneZero.growing_actual_plus_nine_balance))

def NineThirteenFourOlderSeventhPorts
    (b s : Nat → Nat) (H : Nat) : Prop :=
  b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)

private theorem fifth_reverse_index (H : Nat) (hH : 7 ≤ H) :
    H - 5 + 1 = H - 4 := by omega

private theorem seventh_difference (s : Nat) (hs : 10 ≤ s ∧ s ≤ 15) :
    1 ≤ s - 9 ∧ s - 9 ≤ 8 ∧ 9 + (s - 9) = s := by omega

theorem physical_repeated_eleven_older_ports
    (b s : Nat → Nat) (H : Nat) (hb : Admissible H b)
    (hH : 7 ≤ H) (hGrow : carry b H = 1)
    (hMap5 : nextColumns b H 5 = s 5)
    (hMap6 : nextColumns b H 6 = s 6)
    (hB4 : b 4 = 2 + 9 * carry b (H - 4))
    (hLow5 : carry b 5 = carry b (H - 4))
    (hS5 : s 5 = 11) (hS6 : 10 ≤ s 6 ∧ s 6 ≤ 15) :
    NineThirteenFourOlderSeventhPorts b s H := by
  have h5H : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 7) hH
  have h6H : 6 < H := Nat.lt_of_lt_of_le (by decide : 6 < 7) hH
  have hBit4 := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hBit5 := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  have hBit6 := carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6)
  have hBit7 := carry_bounded b H hb.2.2.1 (H - 7) (Nat.sub_le H 7)
  have hPrevious : b (5 - 1) = 2 + 9 * carry b (H - 4) := hB4
  have hUpper : carry b (H - 5 + 1) = carry b (H - 4) := by
    rw [fifth_reverse_index H hH]
  have hOutput5 : nextColumns b H 5 = 2 + 9 := hMap5.trans hS5
  have hNine := ExistingRepeatedElevenPlusNine
    b H 5 2 (carry b (H - 4)) hb (by decide) h5H hGrow
    (Nat.lt_succ_of_le hBit4) hPrevious hLow5 hUpper hOutput5
  have hB5 : b 5 = 9 + 9 * carry b (H - 5) := hNine.1
  have hLow6 : carry b 6 = carry b (H - 5) := hNine.2.1
  have hZero : carry b (H - 5) = 0 →
      carry b (H - 4) = 0 ∧ carry b (H - 6) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using hNine.2.2
  have hReverse5 : carry b (H - 5) =
      (b 5 + carry b (H - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 5 h5H hb.2.2.2.1).2
  have hReverse6 : carry b (H - 6) =
      (b 6 + carry b (H - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 6 h6H hb.2.2.2.1).2
  have hDelay6 : extended b H (H - 6) =
      (b 5 + carry b (H - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 5 h5H hb.2.2.2.1
  have hEmit6 : s 6 = (b 6 + carry b (H - 5)) % 10 +
      (9 + 9 * carry b (H - 5) + carry b (H - 6)) % 10 := by
    simpa only [hLow6, hDelay6, hB5] using
      hMap6.symm.trans (folded_emission_overflow b H 6 h6H hGrow)
  have hDifference := seventh_difference (s 6) hS6
  have hPreviousCarry : SevenColumn.carry
      (9 + 9 * carry b (H - 5)) (carry b (H - 6)) =
      carry b (H - 5) := by
    change (9 + 9 * carry b (H - 5) + carry b (H - 6)) / 10 =
      carry b (H - 5)
    rw [← hB5]
    exact hReverse5.symm
  have hOutput6 : 9 + (s 6 - 9) =
      SevenColumn.lowDigit (b 6) (carry b (H - 5)) +
      SevenColumn.lowDigit (9 + 9 * carry b (H - 5)) (carry b (H - 6)) := by
    simpa only [SevenColumn.lowDigit, hDifference.2.2] using hEmit6
  have hReverse : SevenColumn.carry (b 6) (carry b (H - 7)) =
      carry b (H - 6) := hReverse6.symm
  have hBalanced :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      9 (s 6 - 9) (carry b (H - 5)) (b 6)
      (carry b (H - 6)) (carry b (H - 7))
      hDifference.1 hDifference.2.1 (Nat.lt_succ_of_le hBit5)
      (Nat.lt_succ_of_le (hb.2.2.1 6 h6H))
      (Nat.lt_succ_of_le hBit6) (Nat.lt_succ_of_le hBit7)
      hPreviousCarry hOutput6 hReverse
  have hLow7 : carry b 7 = carry b (H - 6) := by
    change (b 6 + carry b 6) / 10 = carry b (H - 6)
    rw [hLow6]
    exact hBalanced.2
  exact ⟨hB5, hLow6, hZero, hBalanced.1, hLow7⟩

#print axioms physical_repeated_eleven_older_ports
end P196.Direct196Nongrowth.Earlier000NineThirteenFourOlderSeventh

import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

/-! SOURCE_ONLY_UNCOMPILED.
The SAME earlier B→S minimum S5=6 with B4=7+9backB4 forces the
original B5 neutral-nine seed. The accepted all-width nine-tail
endpoint excludes backS6=0; its recurrence is reused unchanged. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenSixteenSixObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- The exact minimum-output scalar, with no bound assumed on a or r. -/
theorem seven_six_nine_seed
    (a p z r : Nat) (hp : p ≤ 1) (hz : z ≤ 1)
    (hReverse : z = (a + r) / 10)
    (hValue : 6 = (a + p) % 10 + (7 + 9 * p + z) % 10) :
    p = 1 ∧ a = 9 ∧ z = 0 ∧ r = 0 ∧ (a + p) / 10 = 1 := by
  have hpCases : p = 0 ∨ p = 1 := by omega
  have hzCases : z = 0 ∨ z = 1 := by omega
  rcases hpCases with rfl | rfl
  · rcases hzCases with rfl | rfl <;>
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at hValue <;>
      omega
  · rcases hzCases with rfl | rfl
    · have hA : a = 9 := by omega
      have hR : r = 0 := by omega
      exact ⟨rfl, hA, rfl, hR, by omega⟩
    · simp only [Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at hValue
      omega

/-- The SAME earlier B/S minimum branch contradicts the accepted nine tail. -/
theorem physical_seven_six_zero_reverse_impossible
    (b s : Nat → Nat) (H J : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hH : 6 ≤ H) (hJH : J = H + 1)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hMap : ∀ i, i < J → nextColumns b H i = s i)
    (hB4 : b 4 = 7 + 9 * carry b (H - 4))
    (hLow5 : carry b 5 = carry b (H - 4))
    (hS5 : s 5 = 6) (hBackS6 : carry s (J - 6) = 0) : False := by
  have h4H : 4 < H := Nat.lt_of_lt_of_le (by decide : 4 < 6) hH
  have h5H : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 6) hH
  have h5J : 5 < J := by
    rw [hJH]
    exact Nat.lt_trans h5H (Nat.lt_succ_self H)
  have hBack5 : carry b (H - 5) = (b 5 + carry b (H - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 5 h5H hb.2.2.2.1).2
  have hDelay5 : extended b H (H - 5) = (b 4 + carry b (H - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 4 h4H hb.2.2.2.1
  have hRawS5 : nextColumns b H 5 = 6 := (hMap 5 h5J).trans hS5
  have hEmit5 : 6 = (b 5 + carry b (H - 4)) % 10 +
      (7 + 9 * carry b (H - 4) + carry b (H - 5)) % 10 := by
    simpa only [hDelay5, hB4, hLow5] using
      hRawS5.symm.trans (folded_emission_overflow b H 5 h5H hPrior.1)
  have hSeed := seven_six_nine_seed (b 5) (carry b (H - 4))
    (carry b (H - 5)) (carry b (H - 6))
    (carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4))
    (carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)) hBack5 hEmit5
  have hB5 : b 5 = 9 := hSeed.2.1
  have hBackB6 : carry b (H - 6) = 0 := hSeed.2.2.2.1
  have hLowB6 : carry b 6 = 1 := by
    change (b 5 + carry b 5) / 10 = 1
    rw [hLow5]
    exact hSeed.2.2.2.2
  have hHead : b 0 ≠ 9 := by
    rw [hPrior.2.2.1]
    decide
  exact growing_nine_tail_from_index b s H J 5 hb hs hJH h5H
    hPrior.1 hMap hHead hB5 hLowB6 hBackB6 hBackS6

#print axioms seven_six_nine_seed
#print axioms physical_seven_six_zero_reverse_impossible
end P196.Direct196Nongrowth.Earlier000NineThirteenSixteenSixObstruction

import Lean
import P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction
import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
The SAME growing B -> S edge at S3=11,S4=9 is a boundary case.
The original private eleven inverse lemmas are reused. The generic public
growing_output_bounds is applied at A=0, so no high-S4 supplier is invoked.
The following flat S -> Q and growing Q -> U maps keep their supplied widths
and yield U5<=2 from the original S low/reverse carries and Q4=0. -/
namespace P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedG7Eleven[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

theorem nine_boundary_source
    (a previous low x y : Nat) (ha : a ≤ 18) (hx : x ≤ 1)
    (hCases : (previous = 9 ∧ low = 0 ∧ x = 0) ∨
      (previous = 18 ∧ low = 1))
    (hBack : x = (a + y) / 10)
    (hEmit : 9 = (a + low) % 10 + (previous + x) % 10) :
    a = 9 * x ∧ (a + low) / 10 = x := by
  rcases hCases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Nat.add_zero, Nat.reduceMod] at hEmit
    have hA : a = 0 := by omega
    subst a
    exact ⟨rfl, rfl⟩
  · have hBits : x = 0 ∨ x = 1 := by omega
    rcases hBits with rfl | rfl
    · simp only [Nat.add_zero, Nat.reduceMod] at hEmit
      have hA : a = 0 := by omega
      subst a
      exact ⟨rfl, rfl⟩
    · simp only [Nat.reduceAdd, Nat.reduceMod] at hEmit
      have hA : a = 9 := by omega
      subst a
      exact ⟨rfl, rfl⟩

theorem growing_eleven_nine_next_le_ten
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 9) :
    FiveSevenFourGrowingIncoming b H ∧
    b 4 = 9 * carry b (H - 4) ∧
    carry b 5 = carry b (H - 4) ∧ nextColumns b H 5 ≤ 10 := by
  have h2 : 2 < H := Nat.lt_of_lt_of_le (by decide : 2 < 6) hH
  have h3 : 3 < H := Nat.lt_of_lt_of_le (by decide : 3 < 6) hH
  have h4 : 4 < H := Nat.lt_of_lt_of_le (by decide : 4 < 6) hH
  have h5 : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 6) hH
  have hBound3 := carry_bounded b H hb.2.2.1 (H - 3) (Nat.sub_le H 3)
  have hBound4 := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hBound5 := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  have hBack3 : carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 3 h3 hb.2.2.2.1).2
  have hDelay3 : extended b H (H - 3) = (b 2 + carry b (H - 3)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 2 h2 hb.2.2.2.1
  have hEmit3 : 11 = (b 3 + carry b 3) % 10 +
      (b 2 + carry b (H - 3)) % 10 := by
    simpa only [hDelay3] using
      hS3.symm.trans (folded_emission_overflow b H 3 h3 hPrior.1)
  have hFourth :
      (b 3 = 9 ∧ carry b 4 = 0 ∧ carry b (H - 4) = 0) ∨
      (b 3 = 18 ∧ carry b 4 = 1) := by
    rcases hPrior.2.2.2.2.2.1 with ⟨hB2, hLow3, _⟩ | ⟨hB2, hLow3, _⟩
    · have hStep := savedG7Eleven[eleven_after_two]
        (b 3) (carry b (H - 3)) (carry b (H - 4))
        (hb.2.2.1 3 h3) hBound3 hBound4 hBack3
        (by simpa only [hB2, hLow3, Nat.add_zero] using hEmit3)
      rcases hStep with ⟨hB3, hBack4⟩ | hB3
      · left
        refine ⟨hB3, ?_, hBack4⟩
        change (b 3 + carry b 3) / 10 = 0
        simpa only [hB3, hLow3]
      · right
        refine ⟨hB3, ?_⟩
        change (b 3 + carry b 3) / 10 = 1
        simpa only [hB3, hLow3]
    · have hB3 := savedG7Eleven[eleven_after_eleven]
        (b 3) (carry b (H - 3)) (carry b (H - 4))
        (hb.2.2.1 3 h3) hBound3 hBound4 hBack3
        (by simpa only [hB2, hLow3] using hEmit3)
      right
      refine ⟨hB3, ?_⟩
      change (b 3 + carry b 3) / 10 = 1
      simpa only [hB3, hLow3]
  have hBack4 : carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 4 h4 hb.2.2.2.1).2
  have hDelay4 : extended b H (H - 4) = (b 3 + carry b (H - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 3 h3 hb.2.2.2.1
  have hEmit4 : 9 = (b 4 + carry b 4) % 10 +
      (b 3 + carry b (H - 4)) % 10 := by
    simpa only [hDelay4] using
      hS4.symm.trans (folded_emission_overflow b H 4 h4 hPrior.1)
  have hBoundary := nine_boundary_source (b 4) (b 3) (carry b 4)
    (carry b (H - 4)) (carry b (H - 5))
    (hb.2.2.1 4 h4) hBound4 hFourth hBack4 hEmit4
  have hLow5 : carry b 5 = carry b (H - 4) := hBoundary.2
  have hDelay5 : extended b H (H - 5) = (b 4 + carry b (H - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 4 h4 hb.2.2.2.1
  have hPrevious5 : SevenColumn.carry
      (0 + 9 * carry b (H - 4)) (carry b (H - 5)) =
      carry b (H - 4) := by
    simpa only [SevenColumn.carry, Nat.zero_add, hBoundary.1] using hBack4.symm
  have hValue5 : nextColumns b H 5 =
      SevenColumn.lowDigit (b 5) (carry b (H - 4)) +
      SevenColumn.lowDigit (0 + 9 * carry b (H - 4)) (carry b (H - 5)) := by
    simpa only [SevenColumn.lowDigit, Nat.zero_add, hDelay5, hLow5, hBoundary.1] using
      folded_emission_overflow b H 5 h5 hPrior.1
  have hBounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    0 (carry b (H - 4)) (nextColumns b H 5) (b 5) (carry b (H - 5))
    (Nat.lt_succ_of_le hBound4) (Nat.lt_succ_of_le hBound5)
    hPrevious5 hValue5
  exact ⟨hPrior, hBoundary.1, hLow5, hBounds.2⟩

theorem flat_nine_zero_growing_next_upper
    (a b c x y z : Nat) (ha : a ≤ 10) (hx : x ≤ 1) (hz : z ≤ 1)
    (hSBack : 1 = (a + x) / 10)
    (hSQ : b = (a + 1) % 10 + (a + x) % 10)
    (hQBack : y = (b + z) / 10)
    (hQU : c = b % 10 + y % 10) :
    b ≤ 2 ∧ y = 0 ∧ c ≤ 2 := by
  have hA : a = 9 ∨ a = 10 := by omega
  have hB : b ≤ 2 := by
    rcases hA with rfl | rfl
    · have hX : x = 1 := by omega
      subst x
      simp only [Nat.reduceAdd, Nat.reduceMod] at hSQ
      omega
    · have hMX : (10 + x) % 10 = x := by omega
      rw [hMX] at hSQ
      simp only [Nat.reduceAdd, Nat.reduceMod] at hSQ
      omega
  have hY : y = 0 := by omega
  have hBM : b % 10 = b := Nat.mod_eq_of_lt (by omega)
  rw [hBM, hY] at hQU
  simp only [Nat.zero_mod, Nat.add_zero] at hQU
  exact ⟨hB, hY, hQU.symm ▸ hB⟩

theorem physical_flat_nine_zero_growing_next_upper
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hKJ : K = J) (hLK : L = K + 1)
    (hcS : carry s J = 0) (hcQ : carry q K = 1)
    (hMapS : ∀ i, i < K → nextColumns s J i = q i)
    (hMapQ : ∀ i, i < L → nextColumns q K i = u i)
    (hS5 : s 5 ≤ 10) (hSLow5 : carry s 5 = 1)
    (hSBack5 : carry s (J - 5) = 1)
    (hQ4 : q 4 = 0) (hQLow5 : carry q 5 = 0) :
    q 5 ≤ 2 ∧ carry q (K - 5) = 0 ∧ u 5 ≤ 2 := by
  have hK6 : 6 ≤ K := hKJ.symm ▸ hJ
  have h5J : 5 < J := Nat.lt_of_lt_of_le (by decide : 5 < 6) hJ
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 6) hK6
  have h4K : 4 < K := Nat.lt_trans (by decide : 4 < 5) h5K
  have h5L : 5 < L := by
    simpa only [hLK] using Nat.lt_of_lt_of_le h5K (Nat.le_succ K)
  have hSReverse : 1 = (s 5 + carry s (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSBack5] using
      (folded_carry_transition s J 5 h5J hs.2.2.2.1).2
  have hSQ : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSLow5] using
      (hMapS 5 h5K).symm.trans
        (folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hcS)
  have hQReverse : carry q (K - 5) = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelayQ5 : extended q K (K - 5) = carry q (K - 5) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ4, Nat.zero_add] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hQU : u 5 = q 5 % 10 + carry q (K - 5) % 10 := by
    simpa only [hQLow5, Nat.add_zero, hDelayQ5] using
      (hMapQ 5 h5L).symm.trans (folded_emission_overflow q K 5 h5K hcQ)
  exact flat_nine_zero_growing_next_upper (s 5) (q 5) (u 5)
    (carry s (J - 6)) (carry q (K - 5)) (carry q (K - 6))
    hS5
    (carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6))
    (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
    hSReverse hSQ hQReverse hQU

#print axioms nine_boundary_source
#print axioms growing_eleven_nine_next_le_ten
#print axioms flat_nine_zero_growing_next_upper
#print axioms physical_flat_nine_zero_growing_next_upper
end P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor

import Lean
import P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

/-! SOURCE_ONLY_UNCOMPILED.
Fill the missing SAME S3=S4=11 growing-source case. The old S4>=12
supplier is reused for the other G9/U13 matched values12 and16.
No old inverse, endpoint18 proof, or predecessor selection is repeated. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedNineGrowing[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

def ElevenElevenGrowingPorts (b : Nat → Nat) (H : Nat) : Prop :=
  nextColumns b H 3 = 11 ∧ nextColumns b H 4 = 11 ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = 2 + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  1 ≤ nextColumns b H 5 ∧ nextColumns b H 5 ≤ 12

def NineThirteenGrowingPorts (b : Nat → Nat) (H : Nat) : Prop :=
  nextColumns b H 3 = 11 ∧
  (nextColumns b H 4 = 11 ∨ nextColumns b H 4 = 12 ∨ nextColumns b H 4 = 16) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1 ∧
  (nextColumns b H 4 = 11 → ElevenElevenGrowingPorts b H) ∧
  (12 ≤ nextColumns b H 4 → TenElevenGrowingPorts b H)

private theorem eleven_sources
    (a p x y : Nat) (ha : a ≤ 18) (hp : p ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hPrev : p = (9 + 9 * p + x) / 10)
    (hBack : x = (a + y) / 10)
    (hEmit : 11 = (a + p) % 10 + (9 + 9 * p + x) % 10) :
    a = 2 + 9 * x ∧ (a + p) / 10 = x := by
  have hPrevious : SevenColumn.carry (9 + 9 * p) x = p := hPrev.symm
  have hReverse : SevenColumn.carry a y = x := hBack.symm
  have hValue : 9 + 2 =
      SevenColumn.lowDigit a p + SevenColumn.lowDigit (9 + 9 * p) x := hEmit
  exact Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    9 2 p a x y (by decide) (by decide)
    (Nat.lt_of_le_of_lt hp (by decide : 1 < 2)) (Nat.lt_succ_of_le ha)
    (Nat.lt_of_le_of_lt hx (by decide : 1 < 2))
    (Nat.lt_of_le_of_lt hy (by decide : 1 < 2)) hPrevious hValue hReverse

private theorem eleven_prefix
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11) :
    b 3 = 9 + 9 * carry b (H - 3) ∧
    carry b 4 = carry b (H - 3) ∧
    carry b 3 ≤ carry b (H - 3) ∧
    (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
    carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 := by
  have h2 := savedNineGrowing[active_five] H 2 hH (by decide)
  have h3 := savedNineGrowing[active_five] H 3 hH (by decide)
  have hBinary := savedNineGrowing[third_binary]
    (b 2) (carry b 3) (carry b (H - 2)) hPrior.2.2.2.2.2.1
  have hx := carry_bounded b H hb.2.2.1 (H - 3) (Nat.sub_le H 3)
  have hy := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hBack3 : carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 3 h3 hb.2.2.2.1).2
  have hDelay3 : extended b H (H - 3) = (b 2 + carry b (H - 3)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 2 h2 hb.2.2.2.1
  have hEmit3 : 11 = (b 3 + carry b 3) % 10 +
      (2 + 9 * carry b 3 + carry b (H - 3)) % 10 := by
    simpa only [hDelay3, hBinary.1] using
      hS3.symm.trans (folded_emission_overflow b H 3 h3 hPrior.1)
  have hThird := savedNineGrowing[third_profile]
    (b 3) (carry b 3) (carry b (H - 3)) (carry b (H - 4))
    (hb.2.2.1 3 h3) hBinary.2 hx hy hBack3 hEmit3
  exact ⟨hThird.1, hThird.2.1, hThird.2.2.1, hThird.2.2.2, hBack3⟩

/-- The missing S4=11 case, with the complete original growing574 input. -/
theorem growing_eleven_eleven_fourth
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 11) :
    FiveSevenFourGrowingIncoming b H ∧ ElevenElevenGrowingPorts b H := by
  have hSaved := hPrior
  obtain ⟨hB3, hLow4, hLow3, hZero, hBack3⟩ :=
    eleven_prefix b H hb hH hPrior hS3
  have h3 := savedNineGrowing[active_five] H 3 hH (by decide)
  have h4 := savedNineGrowing[active_five] H 4 hH (by decide)
  have h5 := savedNineGrowing[active_five] H 5 hH (Nat.le_refl 5)
  have hp := carry_bounded b H hb.2.2.1 (H - 3) (Nat.sub_le H 3)
  have hx := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hy := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  have hBack4 : carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 4 h4 hb.2.2.2.1).2
  have hPrevious : carry b (H - 3) =
      (9 + 9 * carry b (H - 3) + carry b (H - 4)) / 10 := by
    simpa only [hB3] using hBack3
  have hDelay4 : extended b H (H - 4) = (b 3 + carry b (H - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 3 h3 hb.2.2.2.1
  have hEmit4 : 11 = (b 4 + carry b (H - 3)) % 10 +
      (9 + 9 * carry b (H - 3) + carry b (H - 4)) % 10 := by
    simpa only [hDelay4, hLow4, hB3] using
      hS4.symm.trans (folded_emission_overflow b H 4 h4 hPrior.1)
  have hFifth := eleven_sources (b 4) (carry b (H - 3))
    (carry b (H - 4)) (carry b (H - 5))
    (hb.2.2.1 4 h4) hp hx hy hPrevious hBack4 hEmit4
  have hLow5 : carry b 5 = carry b (H - 4) := by
    change (b 4 + carry b 4) / 10 = carry b (H - 4)
    rw [hLow4]
    exact hFifth.2
  have hDelay5 : extended b H (H - 5) = (b 4 + carry b (H - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 4 h4 hb.2.2.2.1
  have hPrevious5 : SevenColumn.carry
      (2 + 9 * carry b (H - 4)) (carry b (H - 5)) = carry b (H - 4) := by
    simpa only [SevenColumn.carry, hFifth.1] using hBack4.symm
  have hValue5 : nextColumns b H 5 =
      SevenColumn.lowDigit (b 5) (carry b (H - 4)) +
      SevenColumn.lowDigit (2 + 9 * carry b (H - 4)) (carry b (H - 5)) := by
    simpa only [SevenColumn.lowDigit, hDelay5, hLow5, hFifth.1] using
      folded_emission_overflow b H 5 h5 hPrior.1
  have hBounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    2 (carry b (H - 4)) (nextColumns b H 5) (b 5) (carry b (H - 5))
    (Nat.lt_of_le_of_lt hx (by decide : 1 < 2))
    (Nat.lt_of_le_of_lt hy (by decide : 1 < 2)) hPrevious5 hValue5
  exact ⟨hSaved, hS3, hS4, hB3, hLow4, hLow3, hZero,
    hFifth.1, hLow5, hBack3, hBack4,
    Nat.le_of_succ_le_succ hBounds.1, hBounds.2⟩

/-- Reuse the previous full supplier for12/16 and the narrow11 theorem.
Both conditional complete provider results remain in the new contract. -/
theorem growing_nine_thirteen_ancestor_fifth
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 11 ∨
      nextColumns b H 4 = 12 ∨ nextColumns b H 4 = 16) :
    FiveSevenFourGrowingIncoming b H ∧ NineThirteenGrowingPorts b H := by
  by_cases hEleven : nextColumns b H 4 = 11
  · have hOld := growing_eleven_eleven_fourth b H hb hH hPrior hS3 hEleven
    obtain ⟨_hThree, _hFour, hB3, hLow4, hLow3, hZero,
      hB4, hLow5, hBack3, hBack4, hMin, hMax⟩ := hOld.2
    have hSource : b 4 =
        (nextColumns b H 4 - 9) + 9 * carry b (H - 4) := by
      simpa only [hEleven, Nat.reduceSub] using hB4
    have hLower : nextColumns b H 4 ≤ nextColumns b H 5 + 10 := by
      simpa only [hEleven, Nat.reduceAdd] using Nat.add_le_add_right hMin 10
    have hUpper : nextColumns b H 5 ≤ nextColumns b H 4 + 1 := by
      simpa only [hEleven, Nat.reduceAdd] using hMax
    refine ⟨hOld.1, hS3, hS4, hB3, hLow4, hLow3, hZero,
      hSource, hLow5, hBack3, hBack4, hLower, hUpper,
      (fun _ => hOld.2), ?_⟩
    intro hHigh
    have hBad : (12 : Nat) ≤ 11 := by simpa only [hEleven] using hHigh
    exact False.elim ((by decide : ¬ (12 : Nat) ≤ 11) hBad)
  · have hRange : 12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18 := by
      rcases hS4 with h11 | h12 | h16
      · exact False.elim (hEleven h11)
      · rw [h12]
        exact ⟨by decide, by decide⟩
      · rw [h16]
        exact ⟨by decide, by decide⟩
    have hOld := growing_ten_eleven_ancestor_fifth b H hb hH hPrior hS3 hRange
    obtain ⟨_hThree, _hFour, hB3, hLow4, hLow3, hZero,
      hB4, hLow5, hBack3, hBack4, _hBoundary, hLower, hUpper⟩ := hOld.2
    refine ⟨hOld.1, hS3, hS4, hB3, hLow4, hLow3, hZero,
      hB4, hLow5, hBack3, hBack4, hLower, hUpper, ?_,
      (fun _ => hOld.2)⟩
    intro h11
    exact False.elim (hEleven h11)

#print axioms growing_eleven_eleven_fourth
#print axioms growing_nine_thirteen_ancestor_fifth
end P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor

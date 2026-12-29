import P196.Direct196Nongrowth.Earlier000FourteenBinaryThirdIncoming

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The S3=12 boundary supplies a growing predecessor B with B2=2 and B3=9.
This module applies the existing incoming14 and incoming7 suppliers to
the SAME two older physical rows. No generic prefix inverse is reproved.
The singular output9 fourth-column ambiguity is retained explicitly.
No actual196 occurrence is asserted by these raw physical endpoints.
-/
namespace P196.Direct196Nongrowth.Earlier000S12IncomingFourth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FourteenBinaryIncoming
open P196.Direct196Nongrowth.Earlier000FourteenBinaryThirdIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

def FourteenTwoContract (r : Nat → Nat) (L a : Nat) : Prop :=
  carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0

def SevenTwoThirdContract (c : Nat → Nat) (L a : Nat) : Prop :=
  (carry c L = 0 ∧ nextWidth c L = L ∧
   c 0 = 3 ∧ c 1 = 10 + 2 * a ∧
   carry c 1 = 0 ∧ carry c 2 = 1 ∧
   carry c (L - 1) = 1 ∧ carry c (L - 2) = 1) ∧
  (c 2 = 10 + 5 * a ∧ carry c (L - 3) = 0 ∧ carry c 3 = 1)

def FourthNineInputCases (r : Nat → Nat) (L a : Nat) : Prop :=
  (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0)

def TwoOlderFourthCases (r c : Nat → Nat) (L a : Nat) : Prop :=
  (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)

private theorem active_four (L i : Nat) (hL : 4 ≤ L) (hi : i ≤ 3) :
    i < L := by omega
private theorem back_four (L : Nat) : L - 1 - 3 = L - 4 := by omega

private theorem fourth_balance (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hc : carry q L = 0) :
    nextColumns q L 3 + 10 * (carry q 4 + carry q (L - 3)) =
      2 * q 3 + carry q 3 + carry q (L - 4) := by
  have h := next_column_no_overflow q L 3
    (active_four L 3 hL (Nat.le_refl 3)) ha.2.2.2.1 hc
  change nextColumns q L 3 + 10 * (carry q 4 + carry q (L - 3)) =
    2 * q 3 + carry q 3 + carry q (L - 1 - 3) at h
  simpa only [back_four L] using h

private theorem scalar_nine (x a z c : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hc : c = (x + a) / 10)
    (he : 9 + 10 * c = 2 * x + a + z) :
    (x = 4 ∧ c = 0 ∧ z + a = 1) ∨
    (a = 1 ∧ x = 9 ∧ c = 1 ∧ z = 0) := by
  have hcBound : c ≤ 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with hZero | hOne
  · exact Or.inl ⟨by omega, hZero, by omega⟩
  · exact Or.inr ⟨by omega, by omega, hOne, by omega⟩

private theorem scalar_four (x z c : Nat)
    (hx : x ≤ 18) (hz : z ≤ 1)
    (hc : c = (x + 1) / 10)
    (he : 4 + 10 * c = 2 * x + 1 + z) :
    x = 1 ∧ c = 0 ∧ z = 1 := by
  have hcBound : c ≤ 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with hZero | hOne
  · exact ⟨by omega, hZero, by omega⟩
  · omega

private theorem scalar_nine_one (x z c : Nat)
    (hx : x ≤ 18) (hz : z ≤ 1)
    (hc : c = (x + 1) / 10)
    (he : 9 + 10 * c = 2 * x + 1 + z) :
    ((x = 4 ∧ c = 0) ∨ (x = 9 ∧ c = 1)) ∧ z = 0 := by
  rcases scalar_nine x 1 z c hx (by decide) hz hc he with hFour | hNine
  · refine ⟨Or.inl ⟨hFour.1, hFour.2.1⟩, ?_⟩
    have hZ := hFour.2.2
    omega
  · exact ⟨Or.inr ⟨hNine.2.1, hNine.2.2.1⟩, hNine.2.2.2⟩

theorem fourteen_two_nine_fourth_predecessor
    (r : Nat → Nat) (L a : Nat)
    (hr : Admissible L r) (hL : 4 ≤ L) (haBit : a ≤ 1)
    (h0 : nextColumns r L 0 = 14)
    (h1 : nextColumns r L 1 = 2 + 9 * a)
    (h2 : nextColumns r L 2 = 2)
    (h3 : nextColumns r L 3 = 9) :
    FourteenTwoContract r L a ∧ FourthNineInputCases r L a := by
  have hOldRaw := fourteen_binary_second_third_predecessor r L a 0 hr
    (Nat.le_trans (by decide : 3 ≤ 4) hL) haBit (by decide) h0 h1
    (by simpa only [Nat.mul_zero, Nat.add_zero] using h2)
  have hOld : FourteenTwoContract r L a := by
    simpa only [FourteenTwoContract, Nat.mul_zero, Nat.add_zero] using hOldRaw
  have hSaved := hOld
  rcases hOld with ⟨hc, _, _, _, _, _, _, hLow3, _, _, hBack3⟩
  have hLow4 : carry r 4 = (r 3 + a) / 10 := by
    change (r 3 + carry r 3) / 10 = (r 3 + a) / 10
    rw [hLow3]
  have hBalance := fourth_balance r L hr hL hc
  simp only [h3, hLow3, hBack3, Nat.add_zero] at hBalance
  have hCases := scalar_nine (r 3) a (carry r (L - 4)) (carry r 4)
    (hr.2.2.1 3 (active_four L 3 hL (Nat.le_refl 3))) haBit
    (carry_bounded r L hr.2.2.1 (L - 4) (Nat.sub_le L 4))
    hLow4 hBalance
  exact ⟨hSaved, hCases⟩

theorem s12_two_older_fourth_profiles
    (r c : Nat → Nat) (L a : Nat)
    (hr : Admissible L r) (hc : Admissible L c)
    (hL : 4 ≤ L) (haBit : a ≤ 1)
    (h0 : nextColumns r L 0 = 14)
    (h1 : nextColumns r L 1 = 2 + 9 * a)
    (h2 : nextColumns r L 2 = 2)
    (h3 : nextColumns r L 3 = 9)
    (hMap : ∀ i, i < L → nextColumns c L i = r i) :
    (FourteenTwoContract r L a ∧ FourthNineInputCases r L a) ∧
    SevenTwoThirdContract c L a ∧ TwoOlderFourthCases r c L a := by
  have hR := fourteen_two_nine_fourth_predecessor r L a hr hL haBit h0 h1 h2 h3
  have hRawR := hR.1
  have hHead := (hMap 0 (active_four L 0 hL (by decide))).trans hRawR.2.2.1
  have hSecond := (hMap 1 (active_four L 1 hL (by decide))).trans hRawR.2.2.2.1
  have hThird := (hMap 2 (active_four L 2 hL (by decide))).trans hRawR.2.2.2.2.1
  have hCRaw := seven_binary_third_predecessor c L a 0 hc
    (Nat.le_trans (by decide : 3 ≤ 4) hL) haBit (by decide) hHead hSecond
    (by simpa only [Nat.mul_zero, Nat.add_zero] using hThird)
  have hC : SevenTwoThirdContract c L a := by
    simpa only [SevenTwoThirdContract, Nat.mul_zero, Nat.add_zero] using hCRaw
  have hLow3 : carry c 3 = 1 := hC.2.2.2
  have hBack3 : carry c (L - 3) = 0 := hC.2.2.1
  have hLow4 : carry c 4 = (c 3 + 1) / 10 := by
    change (c 3 + carry c 3) / 10 = (c 3 + 1) / 10
    rw [hLow3]
  have hBalance := fourth_balance c L hc hL hC.1.1
  have hMap3 := hMap 3 (active_four L 3 hL (Nat.le_refl 3))
  simp only [hMap3, hLow3, hBack3, Nat.add_zero] at hBalance
  have hCoefficient := hc.2.2.1 3 (active_four L 3 hL (Nat.le_refl 3))
  have hBit := carry_bounded c L hc.2.2.1 (L - 4) (Nat.sub_le L 4)
  refine ⟨hR, hC, ?_⟩
  rcases hR.2 with hFour | hNine
  · have hBalance4 := hBalance
    rw [hFour.1] at hBalance4
    have hCFour := scalar_four (c 3) (carry c (L - 4)) (carry c 4)
      hCoefficient hBit hLow4 hBalance4
    exact Or.inl ⟨hFour.1, hFour.2.1, hFour.2.2,
      hCFour.1, hCFour.2.1, hCFour.2.2⟩
  · have hBalance9 := hBalance
    rw [hNine.2.1] at hBalance9
    have hCNine := scalar_nine_one (c 3) (carry c (L - 4)) (carry c 4)
      hCoefficient hBit hLow4 hBalance9
    exact Or.inr ⟨hNine.1, hNine.2.1, hNine.2.2.1, hNine.2.2.2,
      hCNine.1, hCNine.2⟩

#print axioms fourteen_two_nine_fourth_predecessor
#print axioms s12_two_older_fourth_profiles
end P196.Direct196Nongrowth.Earlier000S12IncomingFourth

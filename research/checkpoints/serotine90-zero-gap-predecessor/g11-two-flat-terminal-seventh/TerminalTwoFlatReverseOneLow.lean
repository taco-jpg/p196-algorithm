import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

/-! SOURCE_ONLY_UNCOMPILED.
Exact SAME two-flat-column classification with both incoming ordinary
carries zero, both reflected carries one, and a low final output.
The existing two_flat_bad_values endpoint excludes the e=18 edge. -/
namespace P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TwoFlatReverseOneLowCases (e b d x y : Nat) : Prop :=
  (e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0)

private theorem two_flat_values
    (e b d x y : Nat) (he : e ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hEBack : 1 = (e + x) / 10)
    (hEB : b = e % 10 + (e + x) % 10)
    (hBBack : 1 = (b + y) / 10)
    (hBD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    TwoFlatReverseOneLowCases e b d x y := by
  have hE9 : 9 ≤ e := by omega
  have hB9 : 9 ≤ b := by omega
  have hNotEighteen : e ≠ 18 := by
    intro hEighteen
    have hEBalance : b + 10 * (e / 10 + (e + x) / 10) = 2 * e + x := by
      omega
    have hBBalance : d + 10 * (b / 10 + (b + y) / 10) = 2 * b + y := by
      omega
    have hBad := two_flat_bad_values e b d x y hx hy
      (Or.inr (Or.inr (Or.inr hEighteen))) hEBalance hBBalance
    omega
  have hLowRange : e = 9 ∨ 14 ≤ e := by
    by_cases hNine : e = 9
    · exact Or.inl hNine
    · have hE10 : 10 ≤ e := by omega
      have hLinear : b + 20 = 2 * e + x := by omega
      exact Or.inr (by omega)
  have hCases : e = 9 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17 := by
    omega
  rcases hCases with hNine | hFourteen | hFifteen | hSixteen | hSeventeen
  · have hX : x = 1 := by omega
    have hB : b = 9 := by
      simpa only [hNine, hX, Nat.reduceAdd, Nat.reduceMod] using hEB
    have hY : y = 1 := by omega
    have hD : d = 9 := by
      simpa only [hB, hY, Nat.reduceAdd, Nat.reduceMod] using hBD
    exact Or.inl ⟨hNine, hB, hD, hX, hY⟩
  · have hBLinear : b = 8 + x := by omega
    have hX : x = 1 := by omega
    have hB : b = 9 := by omega
    have hY : y = 1 := by omega
    have hD : d = 9 := by
      simpa only [hB, hY, Nat.reduceAdd, Nat.reduceMod] using hBD
    exact Or.inr (Or.inl ⟨hFourteen, hB, hD, hX, hY⟩)
  · have hB : b = 10 + x := by omega
    have hD : d = 2 * x + y := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hFifteen, hB, hD⟩))
  · have hB : b = 12 + x := by omega
    have hD : d = 4 + 2 * x + y := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hSixteen, hB, hD⟩)))
  · have hBLinear : b = 14 + x := by omega
    have hDLinear : d = 8 + 2 * x + y := by omega
    have hX : x = 0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hSeventeen, by omega, by omega, hX⟩)))

/-- Exact scalar classification; inner carry correlations remain explicit. -/
theorem two_flat_reverse_one_low_cases
    (e b d x y : Nat) (he : e ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hEBack : 1 = (e + x) / 10)
    (hEB : b = e % 10 + (e + x) % 10)
    (hBBack : 1 = (b + y) / 10)
    (hBD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    TwoFlatReverseOneLowCases e b d x y := by
  exact two_flat_values e b d x y he hx hy hEBack hEB hBBack hBD hLow

/-- SAME physical rows and active index, with no terminal head premise. -/
theorem physical_two_flat_reverse_one_low
    (e : Nat → Nat) (M i : Nat) (he : Admissible M e) (hi : i < M)
    (hcE : carry e M = 0)
    (hcB : carry (nextColumns e M) M = 0)
    (hLowE : carry e i = 0)
    (hLowB : carry (nextColumns e M) i = 0)
    (hBackE : carry e (M - i) = 1)
    (hBackB : carry (nextColumns e M) (M - i) = 1)
    (hLowD : nextColumns (nextColumns e M) M i ≤ 9) :
    TwoFlatReverseOneLowCases (e i) (nextColumns e M i)
      (nextColumns (nextColumns e M) M i)
      (carry e (M - (i + 1))) (carry (nextColumns e M) (M - (i + 1))) := by
  let b := nextColumns e M
  have hb : Admissible M b := by
    simpa only [nextWidth, hcE, if_true] using admissible_next e M he
  have hBFlat : carry b M = 0 := hcB
  have hBLow : carry b i = 0 := hLowB
  have hBBack : carry b (M - i) = 1 := hBackB
  have hX := carry_bounded e M he.2.2.1 (M - (i + 1)) (Nat.sub_le M (i + 1))
  have hY := carry_bounded b M hb.2.2.1 (M - (i + 1)) (Nat.sub_le M (i + 1))
  have hEReverse : 1 = (e i + carry e (M - (i + 1))) / 10 := by
    simpa only [Nat.sub_sub, Nat.add_comm 1 i, hBackE] using
      (folded_carry_transition e M i hi he.2.2.2.1).2
  have hBReverse : 1 = (b i + carry b (M - (i + 1))) / 10 := by
    simpa only [Nat.sub_sub, Nat.add_comm 1 i, hBBack] using
      (folded_carry_transition b M i hi hb.2.2.2.1).2
  have hEB : b i = e i % 10 + (e i + carry e (M - (i + 1))) % 10 := by
    simpa only [Nat.sub_sub, Nat.add_comm 1 i, hLowE, Nat.add_zero] using
      folded_emission_no_overflow e M i hi he.2.2.2.1 hcE
  have hBD : nextColumns b M i =
      b i % 10 + (b i + carry b (M - (i + 1))) % 10 := by
    simpa only [Nat.sub_sub, Nat.add_comm 1 i, hBLow, Nat.add_zero] using
      folded_emission_no_overflow b M i hi hb.2.2.2.1 hBFlat
  exact two_flat_reverse_one_low_cases (e i) (b i) (nextColumns b M i)
    (carry e (M - (i + 1))) (carry b (M - (i + 1)))
    (he.2.2.1 i hi) hX hY hEReverse hEB hBReverse hBD hLowD

#print axioms two_flat_reverse_one_low_cases
#print axioms physical_two_flat_reverse_one_low
end P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow

import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Uniform two-step bound at a low-one incoming column. Following carries are not fixed. No classifier replay or original-history assertion is made by this scalar interface. -/
namespace P196.Direct196Nongrowth.TwoNongrowingHighExitBound

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem two_nongrowing_low_one_small_back_sum
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u)
    (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hLow : carry u i = 1)
    (hBackSum : backCarry (nextColumns u L) L i +
      backCarry (nextColumns (nextColumns u L) L) L i ≤ 1) :
    u i ≤ 16 := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hv : Admissible L v := by
    simpa only [v, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [r, v, nextWidth, hcV, if_true] using
      NormalizationBridge.admissible_next v L hv
  change backCarry v L i + backCarry r L i ≤ 1 at hBackSum
  apply Classical.byContradiction
  intro hLarge
  have hUUpper := hu.2.2.1 i hi
  have hIndex : L - 1 - i = L - (i + 1) := by omega
  have hUAfterBit := carry_bounded u L hu.2.2.1
    (L - (i + 1)) (Nat.sub_le _ _)
  change backCarry u L (i + 1) ≤ 1 at hUAfterBit
  have hUEmission := folded_emission_no_overflow u L i hi hu.2.2.2.1 hcU
  rw [hIndex, hLow] at hUEmission
  change v i = (u i + 1) % 10 + (u i + backCarry u L (i + 1)) % 10 at hUEmission
  have hULeft : 8 ≤ (u i + 1) % 10 := by omega
  have hURight : 7 ≤ (u i + backCarry u L (i + 1)) % 10 := by omega
  have hVLower : 15 ≤ v i := by omega
  have hVUpper := hv.2.2.1 i hi
  have hVLowBit := carry_bounded v L hv.2.2.1 i (by omega)
  have hVAfterBit := carry_bounded v L hv.2.2.1
    (L - (i + 1)) (Nat.sub_le _ _)
  change backCarry v L (i + 1) ≤ 1 at hVAfterBit
  have hVEmission := folded_emission_no_overflow v L i hi hv.2.2.2.1 hcV
  rw [hIndex] at hVEmission
  change r i = (v i + carry v i) % 10 +
    (v i + backCarry v L (i + 1)) % 10 at hVEmission
  have hVLeft : 5 ≤ (v i + carry v i) % 10 := by omega
  have hVRight : 5 ≤ (v i + backCarry v L (i + 1)) % 10 := by omega
  have hRLower : 10 ≤ r i := by omega
  have hVBackEquation := back_column_equation v L i hv.2.2.2.1 hi
  have hVOutputBound := output_bounded v (L - 1 - i)
  change backOutput v L i ≤ 9 at hVOutputBound
  have hVBack : 1 ≤ backCarry v L i := by omega
  have hRBackEquation := back_column_equation r L i hr.2.2.2.1 hi
  have hROutputBound := output_bounded r (L - 1 - i)
  change backOutput r L i ≤ 9 at hROutputBound
  have hRBack : 1 ≤ backCarry r L i := by omega
  omega

#print axioms two_nongrowing_low_one_small_back_sum

end P196.Direct196Nongrowth.TwoNongrowingHighExitBound

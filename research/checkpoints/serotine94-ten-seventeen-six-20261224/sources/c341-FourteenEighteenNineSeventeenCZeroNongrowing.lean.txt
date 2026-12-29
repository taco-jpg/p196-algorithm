import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming

/-!
SOURCE_ONLY_NOT_RUN.
The SAME supplied nongrowing v before the C0 incoming row has prefix
[2,9+5*B,13]. Fourth alternatives retain the physical ports B=carry(v,2)
and T=carry(u,4). The second14 arm can consume the external SAME-v fourth
bound {0,1,9}; accepted M230 supplies that actual bound after its original
dependency transport is integrated. No actual entry or membership is assumed.
Two private adapters are literal donor fragments.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroNongrowing

private theorem nongrowing_inverse
    (p : Nat → Nat) (L i v : Nat) (ha : Admissible L p)
    (fit : i < L) (nongrowing : carry p L = 0)
    (positive : 1 ≤ v) (upper : v ≤ 17) (notNine : v ≠ 9)
    (output : nextColumns p L i = v) :
    p i = 10 * carry p (L - i) + (v - carry p i) / 2 ∧
    carry p (L - (i + 1)) = (v - carry p i) % 2 ∧
    carry p (i + 1) = carry p (L - i) := by
  have transition := folded_carry_transition p L i fit ha.2.2.2.1
  have emission := folded_emission_no_overflow p L i fit ha.2.2.2.1 nongrowing
  have lowBit := carry_bounded p L ha.2.2.1 i (by omega)
  have highBit := carry_bounded p L ha.2.2.1 (L - 1 - i) (by omega)
  have old := Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
    v (p i) (carry p i) (carry p (L - i)) (carry p (L - 1 - i))
    positive upper notNine (by have h := ha.2.2.1 i fit; omega)
    (by omega) (by omega)
    (by
      change (p i + carry p (L - 1 - i)) / 10 = carry p (L - i)
      exact transition.2.symm)
    (by
      change v = (p i + carry p i) % 10 + (p i + carry p (L - 1 - i)) % 10
      simpa only [output] using emission)
  have index : L - 1 - i = L - (i + 1) := by omega
  refine ⟨old.1, by simpa only [index] using old.2.1, ?_⟩
  have low : (p i + carry p i) / 10 = carry p (L - i) := old.2.2
  exact transition.1.trans low


private theorem nongrowing_nine_with_high_one_scalar
    (X H : Nat) (_boundX : X ≤ 18) (_bitH : H ≤ 1)
    (_high : 1 = (X + H) / 10)
    (_output : 9 = X % 10 + (X + H) % 10) :
    X = 9 + 5 * (X / 10) ∧ H = 1 ∧ X / 10 ≤ 1 := by
  exact ⟨by omega, by omega, by omega⟩


private theorem fourth_scalar
    (X B T low high : Nat)
    (_boundX : X ≤ 18) (_bitB : B ≤ 1) (_bitT : T ≤ 1)
    (_bitLow : low ≤ 1) (_bitHigh : high ≤ 1)
    (_lower : low = (X + 1) / 10)
    (_upper : 1 - B = (X + high) / 10)
    (_output : 9 + 5 * T = (X + 1) % 10 + (X + high) % 10) :
    high = T ∧
    (B = 0 → X = 14 + 2 * T ∧ low = 1) ∧
    (B = 1 →
      (T = 0 ∧ X = 4 ∧ low = 0) ∨
      (T = 0 ∧ X = 9 ∧ low = 1) ∨
      (T = 1 ∧ X = 6 ∧ low = 0)) := by
  have bCases : B = 0 ∨ B = 1 := by omega
  have tCases : T = 0 ∨ T = 1 := by omega
  rcases bCases with rfl | rfl <;> rcases tCases with rfl | rfl
  all_goals omega

def CZeroOlderNongrowingData
    (v u s : Nat → Nat) (LV LU LS : Nat) : Prop :=
  CZeroOlderData v u s LV LU LS ∧
  carry v LV = 0 ∧ LV = LU ∧ 9 ≤ LV ∧
  ∃ B : Nat, B ≤ 1 ∧ B = carry v 2 ∧
    Prefix v LV 2 (9 + 5 * B) 13 ∧
    carry v 1 = 0 ∧ carry v 2 = B ∧ carry v 3 = 1 ∧
    carry v (LV - 1) = 1 ∧ carry v (LV - 2) = 1 ∧
    carry v (LV - 3) = 1 - B ∧
    carry v (LV - 4) = carry u 4 ∧
    (B = 0 → v 3 = 14 + 2 * carry u 4 ∧ carry v 4 = 1) ∧
    (B = 1 →
      (carry u 4 = 0 ∧ v 3 = 4 ∧ carry v 4 = 0) ∨
      (carry u 4 = 0 ∧ v 3 = 9 ∧ carry v 4 = 1) ∨
      (carry u 4 = 1 ∧ v 3 = 6 ∧ carry v 4 = 0))

theorem physical_c_zero_older_nongrowing
    (v u s : Nat → Nat) (LV LU LS : Nat)
    (data : CZeroOlderData v u s LV LU LS)
    (nongrowing : carry v LV = 0) :
    CZeroOlderNongrowingData v u s LV LU LS := by
  have whole := data
  rcases data with ⟨incoming, haV, vu, _growingArm, _fourteenArm⟩
  rcases incoming with ⟨_fourthS, _haU, _us, _fitS, fitU, _noU, _widthU,
    prefixU, fourthU, bitT, _remainingPorts⟩
  have width : LV = LU := by
    simpa only [nextWidth, nongrowing, if_true] using vu.1.symm
  have fitV : 9 ≤ LV := by omega
  have zero : carry v 0 = 0 := rfl
  have first := nongrowing_inverse v LV 0 5 haV (by omega) nongrowing
    (by decide) (by decide) (by decide)
    ((vu.2 0 (by omega)).symm.trans prefixU.2.1)
  simp only [Nat.sub_zero, zero, nongrowing, Nat.mul_zero,
    Nat.reduceDiv, Nat.reduceMod, Nat.zero_add] at first
  have head : v 0 = 2 := first.1
  have lowOne : carry v 1 = 0 := first.2.2
  have highOne : carry v (LV - 1) = 1 := first.2.1
  have transitionOne := folded_carry_transition v LV 1 (by omega) haV.2.2.2.1
  have emissionOne := folded_emission_no_overflow v LV 1 (by omega)
    haV.2.2.2.1 nongrowing
  have highTwoIndex : LV - 1 - 1 = LV - 2 := by omega
  have secondOut : nextColumns v LV 1 = 9 :=
    (vu.2 1 (by omega)).symm.trans prefixU.2.2.1
  have upperOne : 1 = (v 1 + carry v (LV - 2)) / 10 := by
    simpa only [highOne, highTwoIndex] using transitionOne.2
  have emittedOne : 9 = v 1 % 10 + (v 1 + carry v (LV - 2)) % 10 := by
    simpa only [secondOut, lowOne, highTwoIndex, Nat.add_zero] using emissionOne
  have nine := nongrowing_nine_with_high_one_scalar
    (v 1) (carry v (LV - 2)) (haV.2.2.1 1 (by omega))
    (carry_bounded v LV haV.2.2.1 (LV - 2) (by omega))
    upperOne emittedOne
  have lowTwo : carry v 2 = v 1 / 10 := by
    simpa only [Nat.reduceAdd, lowOne, Nat.add_zero] using transitionOne.1
  have bitB : carry v 2 ≤ 1 :=
    carry_bounded v LV haV.2.2.1 2 (by omega)
  have second : v 1 = 9 + 5 * carry v 2 := by omega
  have highTwo : carry v (LV - 2) = 1 := nine.2.1
  have third := nongrowing_inverse v LV 2 7 haV (by omega) nongrowing
    (by decide) (by decide) (by decide)
    ((vu.2 2 (by omega)).symm.trans prefixU.2.2.2)
  have thirdValue : v 2 = 13 := by
    have value := third.1
    rw [highTwo] at value
    omega
  have highThree : carry v (LV - 3) = 1 - carry v 2 := by
    have value : carry v (LV - 3) = (7 - carry v 2) % 2 := by
      simpa only [Nat.reduceAdd] using third.2.1
    omega
  have lowThree : carry v 3 = 1 := by
    simpa only [Nat.reduceAdd, highTwo] using third.2.2
  have transitionThree := folded_carry_transition v LV 3 (by omega) haV.2.2.2.1
  have emissionThree := folded_emission_no_overflow v LV 3 (by omega)
    haV.2.2.2.1 nongrowing
  have highFourIndex : LV - 1 - 3 = LV - 4 := by omega
  have fourthOut : nextColumns v LV 3 = 9 + 5 * carry u 4 :=
    (vu.2 3 (by omega)).symm.trans fourthU
  have lowerFour : carry v 4 = (v 3 + 1) / 10 := by
    simpa only [Nat.reduceAdd, lowThree] using transitionThree.1
  have upperFour : 1 - carry v 2 = (v 3 + carry v (LV - 4)) / 10 := by
    simpa only [highThree, highFourIndex] using transitionThree.2
  have emittedFour :
      9 + 5 * carry u 4 = (v 3 + 1) % 10 + (v 3 + carry v (LV - 4)) % 10 := by
    simpa only [fourthOut, lowThree, highFourIndex] using emissionThree
  have fourth := fourth_scalar (v 3) (carry v 2) (carry u 4)
    (carry v 4) (carry v (LV - 4)) (haV.2.2.1 3 (by omega)) bitB bitT
    (carry_bounded v LV haV.2.2.1 4 (by omega))
    (carry_bounded v LV haV.2.2.1 (LV - 4) (by omega))
    lowerFour upperFour emittedFour
  exact ⟨whole, nongrowing, width, fitV, carry v 2, bitB, rfl,
    ⟨by omega, head, second, thirdValue⟩,
    lowOne, rfl, lowThree, highOne, highTwo, highThree,
    fourth.1, fourth.2.1, fourth.2.2⟩

/-- Consumes the accepted actual21413 fourth bound on this SAME v. -/
theorem c_zero_nongrowing_second_fourteen_selected
    (v u s : Nat → Nat) (LV LU LS : Nat)
    (data : CZeroOlderNongrowingData v u s LV LU LS)
    (second : v 1 = 14)
    (fourthBound : v 3 = 0 ∨ v 3 = 1 ∨ v 3 = 9) :
    v 3 = 9 ∧ carry u 4 = 0 ∧ carry v 4 = 1 := by
  rcases data with ⟨_whole, _no, _width, _fit,
    B, bitB, _sameB, prefixV, _lowOne, _lowTwo, _lowThree,
    _highOne, _highTwo, _highThree, _highFour, _zeroArm, oneArm⟩
  have oneB : B = 1 := by
    have value := prefixV.2.2.1
    omega
  rcases oneArm oneB with four | nine | six
  · rcases four with ⟨_zeroT, value, _zeroLow⟩
    omega
  · exact ⟨nine.2.1, nine.1, nine.2.2⟩
  · rcases six with ⟨_oneT, value, _zeroLow⟩
    omega

end Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroNongrowing

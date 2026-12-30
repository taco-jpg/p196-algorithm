import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming

/-!
SOURCE_ONLY_NOT_RUN.
A supplied older growing predecessor of the SAME C=1 incoming history.
E=0 forces the older prefix [14,13,9] and fourth0 or5.
E=1 forces the retained F=1 and gives all fourth-column ports, including
the zero-output edge case. Both branches force older width at least7.
The entire COneIncomingData and the SAME v/u/s are retained.
No actual predecessor or canonical representation is selected here.
Three private adapters are literal fragments of the C0 incoming source.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder

private theorem growing_balance
    (p : Nat → Nat) (L i A B : Nat) (ha : Admissible L p)
    (fit : i + 1 < L) (growing : carry p L = 1)
    (positive : 1 ≤ B) (upper : B ≤ 8)
    (previous : p i = A + 9 * carry p (i + 1))
    (samePort : carry p (L - i) = carry p (i + 1))
    (output : nextColumns p L (i + 1) = A + B) :
    p (i + 1) = B + 9 * carry p (L - (i + 1)) ∧
    carry p (i + 2) = carry p (L - (i + 1)) := by
  have back := folded_carry_transition p L i (by omega) ha.2.2.2.1
  have next := folded_carry_transition p L (i + 1) fit ha.2.2.2.1
  have lowBit := carry_bounded p L ha.2.2.1 (i + 1) (by omega)
  have highBit := carry_bounded p L ha.2.2.1 (L - (i + 1)) (by omega)
  have nextHighBit := carry_bounded p L ha.2.2.1 (L - 1 - (i + 1)) (by omega)
  have index : L - 1 - i = L - (i + 1) := by omega
  have delay := folded_delay_update p L i (by omega) ha.2.2.2.1
  have emission := folded_emission_overflow p L (i + 1) fit growing
  rw [delay] at emission
  have old := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    A B (carry p (i + 1)) (p (i + 1)) (carry p (L - (i + 1)))
    (carry p (L - 1 - (i + 1)))
    positive upper (by omega) (by have h := ha.2.2.1 (i + 1) fit; omega)
    (by omega) (by omega)
    (by
      change (A + 9 * carry p (i + 1) + carry p (L - (i + 1))) / 10 =
        carry p (i + 1)
      simpa only [previous, samePort, index] using back.2.symm)
    (by
      change A + B = (p (i + 1) + carry p (i + 1)) % 10 +
        (A + 9 * carry p (i + 1) + carry p (L - (i + 1))) % 10
      simpa only [output, previous, index] using emission)
    (by
      change (p (i + 1) + carry p (L - 1 - (i + 1))) / 10 =
        carry p (L - (i + 1))
      exact next.2.symm)
  refine ⟨old.1, ?_⟩
  have low : (p (i + 1) + carry p (i + 1)) / 10 =
      carry p (L - (i + 1)) := old.2
  simpa only [Nat.add_assoc] using next.1.trans low

private theorem growing_next_bounds
    (p : Nat → Nat) (L i A : Nat) (ha : Admissible L p)
    (fit : i + 1 < L) (growing : carry p L = 1)
    (previous : p i = A + 9 * carry p (i + 1))
    (samePort : carry p (L - i) = carry p (i + 1)) :
    A ≤ nextColumns p L (i + 1) + 1 ∧
    nextColumns p L (i + 1) ≤ A + 10 := by
  have back := folded_carry_transition p L i (by omega) ha.2.2.2.1
  have lowBit := carry_bounded p L ha.2.2.1 (i + 1) (by omega)
  have highBit := carry_bounded p L ha.2.2.1 (L - (i + 1)) (by omega)
  have index : L - 1 - i = L - (i + 1) := by omega
  have delay := folded_delay_update p L i (by omega) ha.2.2.2.1
  have emission := folded_emission_overflow p L (i + 1) fit growing
  rw [delay] at emission
  exact Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    A (carry p (i + 1)) (nextColumns p L (i + 1)) (p (i + 1))
    (carry p (L - (i + 1))) (by omega) (by omega)
    (by
      change (A + 9 * carry p (i + 1) + carry p (L - (i + 1))) / 10 =
        carry p (i + 1)
      simpa only [previous, samePort, index] using back.2.symm)
    (by
      change nextColumns p L (i + 1) =
        (p (i + 1) + carry p (i + 1)) % 10 +
        (A + 9 * carry p (i + 1) + carry p (L - (i + 1))) % 10
      simpa only [previous, index] using emission)

private theorem growing_head
    (p : Nat → Nat) (L A : Nat) (ha : Admissible L p)
    (growing : carry p L = 1) (smallA : A ≤ 9)
    (output : nextColumns p L 0 = A) :
    p 0 = A + 9 ∧ carry p 1 = 1 := by
  have outer := next_column_overflow_outer p L ha.1 growing
  have bound := ha.2.2.1 0 ha.1
  have lowBit := carry_bounded p L ha.2.2.1 1 ha.1
  have highBit := carry_bounded p L ha.2.2.1 (L - 1) (Nat.sub_le L 1)
  have transition := folded_carry_transition p L 0 ha.1 ha.2.2.2.1
  have high : 1 = (p 0 + carry p (L - 1)) / 10 := by
    simpa only [Nat.sub_zero, growing] using transition.2
  exact ⟨by omega, by omega⟩

private theorem e_zero_third_scalar
    (X C H J : Nat) (_boundX : X ≤ 18)
    (_bitC : C ≤ 1) (_bitH : H ≤ 1)
    (_high : H = (X + J) / 10)
    (_output : 3 = (X + C) % 10 + (4 + 9 * C + H) % 10) :
    C = 1 ∧ H = 0 ∧ J = 0 ∧ X = 9 ∧ (X + C) / 10 = 1 := by
  have casesC : C = 0 ∨ C = 1 := by omega
  have casesH : H = 0 ∨ H = 1 := by omega
  rcases casesC with rfl | rfl <;> rcases casesH with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem e_zero_fourth_scalar
    (X Y H : Nat) (_high : 0 = (X + H) / 10)
    (_output : 10 + Y = (X + 1) % 10 + 9)
    (_allowed : Y = 0 ∨ Y = 5) :
    X = Y ∧ (X + 1) / 10 = 0 := by
  omega

private theorem e_one_fourth_scalar
    (X D C H J : Nat) (_boundX : X ≤ 18)
    (_bitD : D ≤ 1) (_bitC : C ≤ 1) (_bitH : H ≤ 1) (_bitJ : J ≤ 1)
    (_high : H = (X + J) / 10)
    (_output : 4 + D = (X + C) % 10 + (4 + 9 * C + H) % 10) :
    X = D + 9 * H ∧ (X + C) / 10 = H ∧
      (D = 0 → H = 1 → C = 1 ∧ J = 1) := by
  have casesC : C = 0 ∨ C = 1 := by omega
  have casesH : H = 0 ∨ H = 1 := by omega
  rcases casesC with rfl | rfl <;> rcases casesH with rfl | rfl <;>
    refine ⟨by omega, by omega, ?_⟩ <;>
    intro zeroD oneH <;> constructor <;> omega

private theorem e_zero_allowed_fourth
    (D F : Nat) (bitD : D ≤ 1) (bitF : F ≤ 1)
    (excluded : D = 0 → F = 1 → False) :
    (D + 9 * F) / 2 = 0 ∨ (D + 9 * F) / 2 = 5 := by
  have casesD : D = 0 ∨ D = 1 := by omega
  have casesF : F = 0 ∨ F = 1 := by omega
  rcases casesD with rfl | rfl <;> rcases casesF with rfl | rfl
  · exact Or.inl (by decide)
  · exact (excluded rfl rfl).elim
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

def COneOlderEZeroData (v s : Nat → Nat) (LV D : Nat) : Prop :=
  Prefix v LV 14 13 9 ∧ v 3 = (D + 9 * carry s 4) / 2 ∧
  (v 3 = 0 ∨ v 3 = 5) ∧
  carry v 2 = 1 ∧ carry v 3 = 1 ∧ carry v 4 = 0 ∧
  carry v (LV - 1) = 1 ∧ carry v (LV - 2) = 0 ∧
  carry v (LV - 3) = 0

def COneOlderEOneData (v u s : Nat → Nat) (LV D : Nat) : Prop :=
  carry s 4 = 1 ∧ u 3 = 4 + D ∧
  Prefix v LV 14 (4 + 9 * carry v 2) (4 + 9 * carry v 3) ∧
  v 3 = D + 9 * carry v 4 ∧
  carry v (LV - 1) = carry v 2 ∧
  carry v (LV - 2) = carry v 3 ∧
  carry v (LV - 3) = carry v 4 ∧
  (D = 0 → carry v 4 = 1 →
    carry v 3 = 1 ∧ carry v (LV - 4) = 1)

def COneOlderGrowingData
    (v u s : Nat → Nat) (LV LU LS D E : Nat) : Prop :=
  COneIncomingData u s LU LS D E ∧
  Admissible LV v ∧ PhysicalStep v u LV LU ∧ carry v LV = 1 ∧
  7 ≤ LV ∧ 8 ≤ LU ∧ LU = LV + 1 ∧
  carry v 1 = 1 ∧ v 1 = 4 + 9 * carry v 2 ∧
  carry v (LV - 1) = carry v 2 ∧
  carry v 2 ≤ 1 ∧ carry v 3 ≤ 1 ∧ carry v 4 ≤ 1 ∧
  (E = 0 → COneOlderEZeroData v s LV D) ∧
  (E = 1 → COneOlderEOneData v u s LV D)

private theorem e_one_required_fourth
    (D F V : Nat) (bitD : D ≤ 1) (bitF : F ≤ 1)
    (value : V = (D + 9 * F) / 2) (lower : 4 ≤ V + 1) :
    F = 1 ∧ V = 4 + D := by
  have casesD : D = 0 ∨ D = 1 := by omega
  have casesF : F = 0 ∨ F = 1 := by omega
  rcases casesD with rfl | rfl <;> rcases casesF with rfl | rfl <;>
    constructor <;> omega

private theorem e_zero_physical_branch
    (v s : Nat → Nat) (LV D : Nat)
    (haV : Admissible LV v) (growsV : carry v LV = 1) (fitSix : 6 ≤ LV)
    (headValue : v 0 = 14) (secondValue : v 1 = 4 + 9 * carry v 2)
    (sameOne : carry v (LV - 1) = carry v 2)
    (bitD : D ≤ 1) (bitFourS : carry s 4 ≤ 1)
    (excluded : D = 0 → carry s 4 = 1 → False)
    (thirdOut : nextColumns v LV 2 = 3)
    (fourthOut : nextColumns v LV 3 = 10 + (D + 9 * carry s 4) / 2) :
    COneOlderEZeroData v s LV D := by
  have bitTwo := carry_bounded v LV haV.2.2.1 2 (by omega)
  have bitHighTwo := carry_bounded v LV haV.2.2.1 (LV - 2) (by omega)
  have transition := folded_carry_transition v LV 2 (by omega) haV.2.2.2.1
  have delay := folded_delay_update v LV 1 (by omega) haV.2.2.2.1
  have emission := folded_emission_overflow v LV 2 (by omega) growsV
  rw [delay] at emission
  have indexDelay : LV - 1 - 1 = LV - 2 := by omega
  have indexHigh : LV - 1 - 2 = LV - 3 := by omega
  have highLaw : carry v (LV - 2) =
      (v 2 + carry v (LV - 3)) / 10 := by
    simpa only [indexHigh] using transition.2
  have output : 3 = (v 2 + carry v 2) % 10 +
      (4 + 9 * carry v 2 + carry v (LV - 2)) % 10 := by
    simpa only [thirdOut, secondValue, indexDelay] using emission
  have row := e_zero_third_scalar (v 2) (carry v 2)
    (carry v (LV - 2)) (carry v (LV - 3))
    (haV.2.2.1 2 (by omega)) bitTwo bitHighTwo highLaw output
  have lowTwo : carry v 2 = 1 := row.1
  have highTwo : carry v (LV - 2) = 0 := row.2.1
  have highThree : carry v (LV - 3) = 0 := row.2.2.1
  have thirdValue : v 2 = 9 := row.2.2.2.1
  have lowThree : carry v 3 = 1 := transition.1.trans row.2.2.2.2
  have allowed := e_zero_allowed_fourth D (carry s 4) bitD bitFourS excluded
  have transitionFour := folded_carry_transition v LV 3 (by omega) haV.2.2.2.1
  have delayFour := folded_delay_update v LV 2 (by omega) haV.2.2.2.1
  have emissionFour := folded_emission_overflow v LV 3 (by omega) growsV
  rw [delayFour] at emissionFour
  have indexFour : LV - 1 - 3 = LV - 4 := by omega
  have highFourLaw : 0 = (v 3 + carry v (LV - 4)) / 10 := by
    simpa only [highThree, indexFour] using transitionFour.2
  have outputFour : 10 + (D + 9 * carry s 4) / 2 =
      (v 3 + 1) % 10 + 9 := by
    simpa only [fourthOut, lowThree, thirdValue, indexHigh,
      highThree, Nat.add_zero, Nat.reduceMod] using emissionFour
  have rowFour := e_zero_fourth_scalar (v 3)
    ((D + 9 * carry s 4) / 2) (carry v (LV - 4))
    highFourLaw outputFour allowed
  have lowFour : carry v 4 = 0 := by
    have low := transitionFour.1
    simpa only [lowThree, rowFour.2] using low
  have prefixV : Prefix v LV 14 13 9 :=
    ⟨by omega, headValue,
      by simpa only [lowTwo, Nat.mul_one, Nat.reduceAdd] using secondValue,
      thirdValue⟩
  have selectedFourth : v 3 = 0 ∨ v 3 = 5 := by
    rcases allowed with zero | five
    · exact Or.inl (rowFour.1.trans zero)
    · exact Or.inr (rowFour.1.trans five)
  exact ⟨prefixV, rowFour.1, selectedFourth, lowTwo, lowThree,
    lowFour, sameOne.trans lowTwo, highTwo, highThree⟩

private theorem e_one_physical_branch
    (v u s : Nat → Nat) (LV D : Nat)
    (haV : Admissible LV v) (growsV : carry v LV = 1) (fitSix : 6 ≤ LV)
    (headValue : v 0 = 14) (secondValue : v 1 = 4 + 9 * carry v 2)
    (sameOne : carry v (LV - 1) = carry v 2)
    (bitD : D ≤ 1) (bitFourS : carry s 4 ≤ 1)
    (thirdOut : nextColumns v LV 2 = 8)
    (fourthOut : nextColumns v LV 3 = u 3)
    (fourthU : u 3 = (D + 9 * carry s 4) / 2) :
    COneOlderEOneData v u s LV D := by
  have third := growing_balance v LV 1 4 4 haV (by omega) growsV
    (by decide) (by decide) secondValue sameOne thirdOut
  simp only [Nat.reduceAdd] at third
  have thirdValue : v 2 = 4 + 9 * carry v 3 :=
    third.1.trans (congrArg (fun z : Nat => 4 + 9 * z) third.2.symm)
  have sameTwo : carry v (LV - 2) = carry v 3 := third.2.symm
  have bounds := growing_next_bounds v LV 2 4 haV (by omega) growsV
    thirdValue sameTwo
  have lower : 4 ≤ u 3 + 1 := by
    simpa only [fourthOut] using bounds.1
  have selected := e_one_required_fourth D (carry s 4) (u 3)
    bitD bitFourS fourthU lower
  have oneF : carry s 4 = 1 := selected.1
  have valueU : u 3 = 4 + D := selected.2
  have bitThree := carry_bounded v LV haV.2.2.1 3 (by omega)
  have bitHighThree := carry_bounded v LV haV.2.2.1 (LV - 3) (by omega)
  have bitHighFour := carry_bounded v LV haV.2.2.1 (LV - 4) (by omega)
  have transition := folded_carry_transition v LV 3 (by omega) haV.2.2.2.1
  have delay := folded_delay_update v LV 2 (by omega) haV.2.2.2.1
  have emission := folded_emission_overflow v LV 3 (by omega) growsV
  rw [delay] at emission
  have indexDelay : LV - 1 - 2 = LV - 3 := by omega
  have indexHigh : LV - 1 - 3 = LV - 4 := by omega
  have highLaw : carry v (LV - 3) =
      (v 3 + carry v (LV - 4)) / 10 := by
    simpa only [indexHigh] using transition.2
  have output : 4 + D = (v 3 + carry v 3) % 10 +
      (4 + 9 * carry v 3 + carry v (LV - 3)) % 10 := by
    simpa only [fourthOut, valueU, thirdValue, indexDelay] using emission
  have row := e_one_fourth_scalar (v 3) D (carry v 3)
    (carry v (LV - 3)) (carry v (LV - 4))
    (haV.2.2.1 3 (by omega)) bitD bitThree bitHighThree bitHighFour highLaw output
  have lowFour : carry v 4 = carry v (LV - 3) :=
    transition.1.trans row.2.1
  have fourthValue : v 3 = D + 9 * carry v 4 :=
    row.1.trans (congrArg (fun z : Nat => D + 9 * z) lowFour.symm)
  have exceptional : D = 0 → carry v 4 = 1 →
      carry v 3 = 1 ∧ carry v (LV - 4) = 1 := by
    intro zeroD oneC
    exact row.2.2 zeroD (lowFour.symm.trans oneC)
  exact ⟨oneF, valueU, ⟨by omega, headValue, secondValue, thirdValue⟩,
    fourthValue, sameOne, sameTwo, lowFour.symm, exceptional⟩

private theorem growing_width_seven
    (v u s : Nat → Nat) (LV D E : Nat)
    (haV : Admissible LV v) (fitSix : 6 ≤ LV)
    (bitD : D ≤ 1) (bitE : E ≤ 1)
    (zeroBranch : E = 0 → COneOlderEZeroData v s LV D)
    (oneBranch : E = 1 → COneOlderEOneData v u s LV D) :
    7 ≤ LV := by
  by_cases seven : 7 ≤ LV
  · exact seven
  have six : LV = 6 := by omega
  have reflection := haV.2.2.2.1 2 (by omega)
  have same : v 2 = v 3 := by simpa only [six] using reflection
  by_cases zeroE : E = 0
  · rcases zeroBranch zeroE with ⟨prefixV, _fourth, allowed, _ports⟩
    have thirdValue := prefixV.2.2.2
    omega
  · have oneE : E = 1 := by omega
    rcases oneBranch oneE with ⟨_oneF, _fourthU, prefixV, fourthValue, _ports⟩
    have thirdValue := prefixV.2.2.2
    omega

theorem physical_c_one_older_growing
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) (growsV : carry v LV = 1) :
    COneOlderGrowingData v u s LV LU LS D E := by
  have whole := data
  rcases data with ⟨sData, _haU, _us, _fitS, fitU, _fitLS,
    _nongrowingU, _widthU, prefixU, fourthU,
    _lowOneU, _lowTwoU, _lowThreeU, _lowFourU,
    _highOneU, _highTwoU, _highThreeU, _highFourU⟩
  rcases sData with ⟨bitD, bitE, _prefixS, _lowThirdS,
    F, bitF, _fourthS, lowFourS, _highThirdS, exceptionalS⟩
  have bitFourS : carry s 4 ≤ 1 := by omega
  have exceptional : D = 0 → carry s 4 = 1 → E = 1 := by
    intro zeroD oneF
    exact (exceptionalS zeroD (by omega)).1
  have width : LU = LV + 1 := by
    simpa only [nextWidth, growsV, Nat.one_ne_zero, if_false] using vu.1
  have fitSix : 6 ≤ LV := by omega
  have head := growing_head v LV 5 haV growsV (by decide)
    ((vu.2 0 (by omega)).symm.trans prefixU.2.1)
  have second := growing_balance v LV 0 5 4 haV (by omega) growsV
    (by decide) (by decide)
    (by simpa only [Nat.reduceAdd, head.2, Nat.mul_one] using head.1)
    (by simp only [Nat.sub_zero, Nat.zero_add, growsV, head.2])
    ((vu.2 1 (by omega)).symm.trans prefixU.2.2.1)
  simp only [Nat.reduceAdd] at second
  have secondValue : v 1 = 4 + 9 * carry v 2 :=
    second.1.trans (congrArg (fun z : Nat => 4 + 9 * z) second.2.symm)
  have sameOne : carry v (LV - 1) = carry v 2 := second.2.symm
  have bitTwo := carry_bounded v LV haV.2.2.1 2 (by omega)
  have bitThree := carry_bounded v LV haV.2.2.1 3 (by omega)
  have bitFour := carry_bounded v LV haV.2.2.1 4 (by omega)
  have thirdOut : nextColumns v LV 2 = 3 + 5 * E :=
    (vu.2 2 (by omega)).symm.trans prefixU.2.2.2
  have fourthOut : nextColumns v LV 3 = u 3 := (vu.2 3 (by omega)).symm
  have zeroBranch : E = 0 → COneOlderEZeroData v s LV D := by
    intro zeroE
    have excluded : D = 0 → carry s 4 = 1 → False := by
      intro zeroD oneF
      exact Nat.zero_ne_one (zeroE.symm.trans (exceptional zeroD oneF))
    have thirdZero : nextColumns v LV 2 = 3 := by
      simpa only [zeroE, Nat.mul_zero, Nat.add_zero] using thirdOut
    have valueU : u 3 = 10 + (D + 9 * carry s 4) / 2 := by
      simpa only [zeroE, Nat.sub_zero, Nat.mul_one] using fourthU
    exact e_zero_physical_branch v s LV D haV growsV fitSix head.1
      secondValue sameOne bitD bitFourS excluded thirdZero (fourthOut.trans valueU)
  have oneBranch : E = 1 → COneOlderEOneData v u s LV D := by
    intro oneE
    have thirdOne : nextColumns v LV 2 = 8 := by
      simpa only [oneE, Nat.mul_one, Nat.reduceAdd] using thirdOut
    have valueU : u 3 = (D + 9 * carry s 4) / 2 := by
      simpa only [oneE, Nat.sub_self, Nat.mul_zero, Nat.zero_add] using fourthU
    exact e_one_physical_branch v u s LV D haV growsV fitSix head.1
      secondValue sameOne bitD bitFourS thirdOne fourthOut valueU
  have fitSeven := growing_width_seven v u s LV D E
    haV fitSix bitD bitE zeroBranch oneBranch
  exact ⟨whole, haV, vu, growsV, fitSeven, by omega, width,
    head.2, secondValue, sameOne, bitTwo, bitThree, bitFour,
    zeroBranch, oneBranch⟩

def COneOlderData (v u s : Nat → Nat) (LV LU LS D E : Nat) : Prop :=
  COneIncomingData u s LU LS D E ∧ Admissible LV v ∧ PhysicalStep v u LV LU ∧
  (carry v LV = 1 → COneOlderGrowingData v u s LV LU LS D E) ∧
  (E = 1 → carry s 4 = 0 → carry v LV = 0 ∧ LV = LU ∧ 7 ≤ LV)

theorem physical_c_one_older
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) :
    COneOlderData v u s LV LU LS D E := by
  refine ⟨data, haV, vu, ?_, ?_⟩
  · intro growsV
    exact physical_c_one_older_growing v u s LV LU LS D E haV vu data growsV
  · intro oneE zeroF
    have totalBit := carry_bounded v LV haV.2.2.1 LV (Nat.le_refl LV)
    have nongrowing : carry v LV = 0 := by
      by_cases no : carry v LV = 0
      · exact no
      · have grows : carry v LV = 1 := by omega
        have row := physical_c_one_older_growing v u s LV LU LS D E haV vu data grows
        rcases row with ⟨_whole, _haV, _vu, _grows, _fitV, _fitU, _width,
          _lowOne, _second, _sameOne, _bitTwo, _bitThree, _bitFour,
          _zeroBranch, oneBranch⟩
        have oneF := (oneBranch oneE).1
        omega
    have width : LV = LU := by
      simpa only [nextWidth, nongrowing, if_true] using vu.1.symm
    have fitU : 7 ≤ LU := data.2.2.2.2.1
    exact ⟨nongrowing, width, by omega⟩

end Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder

import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroFourth

/-!
SOURCE_ONLY_NOT_RUN.
A supplied predecessor of the SAME C=0 oldest row is nongrowing with
prefix [5,9,7] and fourth entry 9 or14, with all reflected ports retained.
The tentative fourth entry4 is not a conclusion of this source.
A supplied growing predecessor one step earlier requires the fourth9
alternative and has a complete four-column growing port description.
No canonical word is chosen, no age premise is added, and no live-prefix
exclusion is claimed. Four private adapters are literal parent fragments.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroFourth

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming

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

private theorem growing_ten_eighteen_impossible
    (u : Nat → Nat) (LU : Nat) (haU : Admissible LU u)
    (fitU : 2 ≤ LU) (growsU : carry u LU = 1)
    (firstOut : nextColumns u LU 0 = 10)
    (secondOut : nextColumns u LU 1 = 18) : False := by
  have outer := next_column_overflow_outer u LU haU.1 growsU
  have bound := haU.2.2.1 0 haU.1
  have lowOneLaw : carry u 1 = u 0 / 10 := by rfl
  have first : u 0 = 9 := by omega
  have lowOne : carry u 1 = 0 := by omega
  have bitHigh := carry_bounded u LU haU.2.2.1 (LU - 1) (Nat.sub_le LU 1)
  have transition := folded_carry_transition u LU 0 haU.1 haU.2.2.2.1
  have highLaw : 1 = (u 0 + carry u (LU - 1)) / 10 := by
    simpa only [Nat.sub_zero, growsU] using transition.2
  have highOne : carry u (LU - 1) = 1 := by omega
  have delay := folded_delay_update u LU 0 haU.1 haU.2.2.2.1
  have zeroDelay : extended u LU (LU - 1) = 0 := by
    change extended u LU (LU - 1) = (u 0 + carry u (LU - 1)) % 10 at delay
    rw [first, highOne] at delay
    exact delay
  have emitted : 18 = u 1 % 10 := by
    simpa only [secondOut, lowOne, zeroDelay, Nat.add_zero] using
      (folded_emission_overflow u LU 1 (by omega) growsU)
  have small := Nat.mod_lt (u 1) (by decide : 0 < 10)
  omega

private theorem nongrowing_nine_with_high_one_scalar
    (X H : Nat) (_boundX : X ≤ 18) (_bitH : H ≤ 1)
    (_high : 1 = (X + H) / 10)
    (_output : 9 = X % 10 + (X + H) % 10) :
    X = 9 + 5 * (X / 10) ∧ H = 1 ∧ X / 10 ≤ 1 := by
  exact ⟨by omega, by omega, by omega⟩

theorem c_zero_width_ge_nine
    (s : Nat → Nat) (LS : Nat) (data : CZeroFourthData s LS) :
    9 ≤ LS := by
  rcases data with ⟨fitEight, _prefixS, _fourthS, _lowThree, lowFour,
    _highThree, highFour⟩
  by_cases nine : 9 ≤ LS
  · exact nine
  · have eight : LS = 8 := by omega
    have index : LS - 4 = 4 := by omega
    rw [index] at highFour
    omega

def CZeroIncomingData (u s : Nat → Nat) (LU LS : Nat) : Prop :=
  CZeroFourthData s LS ∧ Admissible LU u ∧ PhysicalStep u s LU LS ∧
  9 ≤ LS ∧ 9 ≤ LU ∧ carry u LU = 0 ∧ LU = LS ∧
  Prefix u LU 5 9 7 ∧ u 3 = 9 + 5 * carry u 4 ∧ carry u 4 ≤ 1 ∧
  carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u 3 = 0 ∧
  carry u (LU - 1) = 0 ∧ carry u (LU - 2) = 0 ∧
  carry u (LU - 3) = 1 ∧ carry u (LU - 4) = 1

theorem physical_c_zero_incoming
    (u s : Nat → Nat) (LU LS : Nat)
    (haU : Admissible LU u) (us : PhysicalStep u s LU LS)
    (data : CZeroFourthData s LS) :
    CZeroIncomingData u s LU LS := by
  have fitS : 9 ≤ LS := c_zero_width_ge_nine s LS data
  have fitU : 8 ≤ LU := by
    have width := us.1
    unfold nextWidth at width
    split at width <;> omega
  have prefixS := data.2.1
  have fourthS := data.2.2.1
  have firstOut : nextColumns u LU 0 = 10 :=
    (us.2 0 (by omega)).symm.trans prefixS.2.1
  have secondOut : nextColumns u LU 1 = 18 :=
    (us.2 1 (by omega)).symm.trans prefixS.2.2.1
  have totalBit := carry_bounded u LU haU.2.2.1 LU (Nat.le_refl LU)
  have nongrowing : carry u LU = 0 := by
    by_cases no : carry u LU = 0
    · exact no
    · have grows : carry u LU = 1 := by omega
      exact (growing_ten_eighteen_impossible u LU haU (by omega)
        grows firstOut secondOut).elim
  have width : LU = LS := by
    simpa only [nextWidth, nongrowing, if_true] using us.1.symm
  have fitNine : 9 ≤ LU := by omega
  have zero : carry u 0 = 0 := rfl
  have first := even_no_overflow_inverse u LU 0 5 haU (by omega) nongrowing
    zero (by simpa only [Nat.sub_zero] using nongrowing)
    (by simpa only [Nat.reduceMul] using firstOut)
  have highOne : carry u (LU - 1) = 0 := by
    simpa only [Nat.sub_zero] using first.2.2
  have second := even_no_overflow_inverse u LU 1 9 haU (by omega) nongrowing
    first.2.1 highOne (by simpa only [Nat.reduceMul] using secondOut)
  have highTwo : carry u (LU - 2) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using second.2.2
  have third := nongrowing_inverse u LU 2 15 haU (by omega) nongrowing
    (by decide) (by decide) (by decide)
    ((us.2 2 (by omega)).symm.trans prefixS.2.2.2)
  simp only [second.2.1, highTwo, Nat.mul_zero, Nat.sub_zero,
    Nat.reduceDiv, Nat.reduceMod] at third
  have transition := folded_carry_transition u LU 3 (by omega) haU.2.2.2.1
  have emission := folded_emission_no_overflow u LU 3 (by omega)
    haU.2.2.2.1 nongrowing
  have bitHighFour := carry_bounded u LU haU.2.2.1 (LU - 4) (by omega)
  have highIndex : LU - 1 - 3 = LU - 4 := by omega
  have highLaw : 1 = (u 3 + carry u (LU - 4)) / 10 := by
    simpa only [third.2.1, highIndex] using transition.2
  have output : 9 = u 3 % 10 + (u 3 + carry u (LU - 4)) % 10 := by
    have fourthOut : nextColumns u LU 3 = 9 :=
      (us.2 3 (by omega)).symm.trans fourthS
    simpa only [fourthOut, third.2.2, highIndex, Nat.add_zero] using emission
  have row := nongrowing_nine_with_high_one_scalar (u 3) (carry u (LU - 4))
    (haU.2.2.1 3 (by omega)) bitHighFour highLaw output
  have lowFour : carry u 4 = u 3 / 10 := by
    simpa only [third.2.2, Nat.add_zero] using transition.1
  have fourth : u 3 = 9 + 5 * carry u 4 := by omega
  have bitFour : carry u 4 ≤ 1 := by omega
  exact ⟨data, haU, us, fitS, fitNine, nongrowing, width,
    ⟨by omega, first.1, second.1, third.1⟩, fourth, bitFour,
    first.2.1, second.2.1, third.2.2, highOne, highTwo,
    third.2.1, row.2.1⟩

def CZeroOlderGrowingData (v u s : Nat → Nat) (LV LU LS : Nat) : Prop :=
  CZeroIncomingData u s LU LS ∧ Admissible LV v ∧ PhysicalStep v u LV LU ∧
  carry v LV = 1 ∧ 8 ≤ LV ∧ LU = LV + 1 ∧ carry u 4 = 0 ∧ u 3 = 9 ∧
  Prefix v LV 14 (4 + 9 * carry v 2) (3 + 9 * carry v 3) ∧
  v 3 = 6 + 9 * carry v 4 ∧ carry v 1 = 1 ∧
  carry v (LV - 1) = carry v 2 ∧
  carry v (LV - 2) = carry v 3 ∧
  carry v (LV - 3) = carry v 4 ∧
  carry v 2 ≤ 1 ∧ carry v 3 ≤ 1 ∧ carry v 4 ≤ 1

private theorem c_zero_older_growing
    (v u s : Nat → Nat) (LV LU LS : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : CZeroIncomingData u s LU LS) (growsV : carry v LV = 1) :
    CZeroOlderGrowingData v u s LV LU LS := by
  have whole := data
  rcases data with ⟨_sData, _haU, _us, _fitS, fitU, _noU, _widthU,
    prefixU, fourthU, bitFourU, _lowOneU, _lowTwoU, _lowThreeU,
    _highOneU, _highTwoU, _highThreeU, _highFourU⟩
  have width : LU = LV + 1 := by
    simpa only [nextWidth, growsV, Nat.one_ne_zero, if_false] using vu.1
  have fitV : 8 ≤ LV := by omega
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
  have third := growing_balance v LV 1 4 3 haV (by omega) growsV
    (by decide) (by decide) secondValue sameOne
    ((vu.2 2 (by omega)).symm.trans prefixU.2.2.2)
  simp only [Nat.reduceAdd] at third
  have thirdValue : v 2 = 3 + 9 * carry v 3 :=
    third.1.trans (congrArg (fun z : Nat => 3 + 9 * z) third.2.symm)
  have sameTwo : carry v (LV - 2) = carry v 3 := third.2.symm
  have bounds := growing_next_bounds v LV 2 3 haV (by omega) growsV
    thirdValue sameTwo
  have fourthOut : nextColumns v LV 3 = u 3 := (vu.2 3 (by omega)).symm
  have fourthUpper : nextColumns v LV 3 ≤ 13 := bounds.2
  have zeroFourU : carry u 4 = 0 := by omega
  have fourthNine : u 3 = 9 := by omega
  have fourth := growing_balance v LV 2 3 6 haV (by omega) growsV
    (by decide) (by decide) thirdValue sameTwo
    (by simpa only [Nat.reduceAdd] using fourthOut.trans fourthNine)
  simp only [Nat.reduceAdd] at fourth
  have fourthValue : v 3 = 6 + 9 * carry v 4 :=
    fourth.1.trans (congrArg (fun z : Nat => 6 + 9 * z) fourth.2.symm)
  have sameThree : carry v (LV - 3) = carry v 4 := fourth.2.symm
  have bitTwo := carry_bounded v LV haV.2.2.1 2 (by omega)
  have bitThree := carry_bounded v LV haV.2.2.1 3 (by omega)
  have bitFour := carry_bounded v LV haV.2.2.1 4 (by omega)
  exact ⟨whole, haV, vu, growsV, fitV, width, zeroFourU, fourthNine,
    ⟨by omega, head.1, secondValue, thirdValue⟩,
    fourthValue, head.2, sameOne, sameTwo, sameThree, bitTwo, bitThree, bitFour⟩

def CZeroOlderData (v u s : Nat → Nat) (LV LU LS : Nat) : Prop :=
  CZeroIncomingData u s LU LS ∧ Admissible LV v ∧ PhysicalStep v u LV LU ∧
  (carry v LV = 1 → CZeroOlderGrowingData v u s LV LU LS) ∧
  (u 3 = 14 → carry v LV = 0 ∧ LV = LU ∧ 9 ≤ LV)

theorem physical_c_zero_older
    (v u s : Nat → Nat) (LV LU LS : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : CZeroIncomingData u s LU LS) :
    CZeroOlderData v u s LV LU LS := by
  refine ⟨data, haV, vu, ?_, ?_⟩
  · intro growsV
    exact c_zero_older_growing v u s LV LU LS haV vu data growsV
  · intro fourteen
    have bitTotal := carry_bounded v LV haV.2.2.1 LV (Nat.le_refl LV)
    have nongrowing : carry v LV = 0 := by
      by_cases no : carry v LV = 0
      · exact no
      · have grows : carry v LV = 1 := by omega
        have row := c_zero_older_growing v u s LV LU LS haV vu data grows
        rcases row with ⟨_whole, _haV, _vu, _grows, _fitV, _width,
          _zeroFour, nine, _rest⟩
        omega
    have width : LV = LU := by
      simpa only [nextWidth, nongrowing, if_true] using vu.1.symm
    have fitU : 9 ≤ LU := data.2.2.2.2.1
    exact ⟨nongrowing, width, by omega⟩

end Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming

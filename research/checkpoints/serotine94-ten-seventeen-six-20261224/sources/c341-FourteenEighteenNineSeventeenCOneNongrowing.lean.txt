import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder

/-!
SOURCE_ONLY_NOT_RUN.
Refine the nongrowing SAME v in the supplied v -> u -> s C=1 history.
All old incoming and growing-branch data remain available.
The four possible v prefixes are [2,9,11], [2,14,11], [2,9,14],
and [2,14,13]. The retained E=1,F=0 case forces the second carry to1.
A supplied older predecessor of a second14 row must be nongrowing and
has prefix [1,7,5+E]. No actual word or canonical representation is chosen.
Private inverse/balance adapters are literal previously reviewed fragments.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenCOneNongrowing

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

private theorem zero_after_one_scalar
    (X H K : Nat) (_boundX : X ≤ 18) (_bitH : H ≤ 1)
    (_high : K = (X + H) / 10)
    (_output : 0 = (X + 1) % 10 + (X + H) % 10) :
    X = 9 ∧ H = 1 ∧ K = 1 ∧ (X + 1) / 10 = 1 := by
  exact ⟨by omega, by omega, by omega, by omega⟩

def COneNongrowingEZeroData (v s : Nat → Nat) (LV D : Nat) : Prop :=
  v 2 = 11 ∧ carry v (LV - 3) = 1 - carry v 2 ∧
  carry v 4 = 1 - carry v 2 ∧
  (carry s 4 = 0 →
    v 3 = 14 - 10 * carry v 2 ∧ carry v (LV - 4) = 1) ∧
  (carry s 4 = 1 →
    D = 1 ∧ v 3 = 17 - 10 * carry v 2 ∧ carry v (LV - 4) = 0)

def COneNongrowingEOneData (v s : Nat → Nat) (LV D : Nat) : Prop :=
  v 2 = 14 - carry v 2 ∧ carry v (LV - 3) = carry v 2 ∧
  carry v 4 = carry v 2 ∧
  (carry s 4 = 0 →
    carry v 2 = 1 ∧ v 3 = 9 ∧ carry v (LV - 4) = 1) ∧
  (carry s 4 = 1 →
    v 3 = 1 + D + 10 * carry v 2 ∧ carry v (LV - 4) = 1 - D)

def COneOlderNongrowingData
    (v u s : Nat → Nat) (LV LU LS D E : Nat) : Prop :=
  COneIncomingData u s LU LS D E ∧
  Admissible LV v ∧ PhysicalStep v u LV LU ∧
  carry v LV = 0 ∧ LV = LU ∧ 7 ≤ LV ∧
  Prefix v LV 2 (9 + 5 * carry v 2)
    (10 + (3 + 5 * E - carry v 2) / 2) ∧
  carry v 1 = 0 ∧ carry v 2 ≤ 1 ∧ carry v 3 = 1 ∧
  carry v (LV - 1) = 1 ∧ carry v (LV - 2) = 1 ∧
  carry v (LV - 3) = (3 + 5 * E - carry v 2) % 2 ∧
  carry v 4 = carry v (LV - 3) ∧
  (E = 0 → COneNongrowingEZeroData v s LV D) ∧
  (E = 1 → COneNongrowingEOneData v s LV D) ∧
  (E = 1 → 8 ≤ LV) ∧ (carry s 4 = 1 → 8 ≤ LV)

theorem physical_c_one_older_nongrowing
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) (nongrowingV : carry v LV = 0) :
    COneOlderNongrowingData v u s LV LU LS D E := by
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
  have width : LV = LU := by
    simpa only [nextWidth, nongrowingV, if_true] using vu.1.symm
  have fitV : 7 ≤ LV := by omega
  have firstOut : nextColumns v LV 0 = 5 :=
    (vu.2 0 (by omega)).symm.trans prefixU.2.1
  have zeroV : carry v 0 = 0 := rfl
  have first := nongrowing_inverse v LV 0 5 haV (by omega) nongrowingV
    (by decide) (by decide) (by decide) firstOut
  have headV : v 0 = 2 := by
    simpa only [Nat.sub_zero, nongrowingV, zeroV, Nat.mul_zero,
      Nat.zero_add, Nat.reduceDiv] using first.1
  have highOne : carry v (LV - 1) = 1 := by
    simpa only [Nat.zero_add, zeroV, Nat.sub_zero, Nat.reduceMod] using first.2.1
  have lowOne : carry v 1 = 0 := by
    simpa only [Nat.zero_add, Nat.sub_zero, nongrowingV] using first.2.2
  have secondOut : nextColumns v LV 1 = 9 :=
    (vu.2 1 (by omega)).symm.trans prefixU.2.2.1
  have secondTransition := folded_carry_transition v LV 1 (by omega) haV.2.2.2.1
  have secondEmission := folded_emission_no_overflow v LV 1 (by omega)
    haV.2.2.2.1 nongrowingV
  have indexTwo : LV - 1 - 1 = LV - 2 := by omega
  have secondHigh : 1 = (v 1 + carry v (LV - 2)) / 10 := by
    simpa only [highOne, indexTwo] using secondTransition.2
  have secondOutput : 9 = v 1 % 10 + (v 1 + carry v (LV - 2)) % 10 := by
    simpa only [secondOut, lowOne, indexTwo, Nat.add_zero] using secondEmission
  have second := nongrowing_nine_with_high_one_scalar
    (v 1) (carry v (LV - 2)) (haV.2.2.1 1 (by omega))
    (carry_bounded v LV haV.2.2.1 (LV - 2) (by omega))
    secondHigh secondOutput
  have lowTwoLaw : carry v 2 = v 1 / 10 := by
    simpa only [lowOne, Nat.add_zero] using secondTransition.1
  have secondV : v 1 = 9 + 5 * carry v 2 := by
    simpa only [← lowTwoLaw] using second.1
  have highTwo : carry v (LV - 2) = 1 := second.2.1
  have bitTwo : carry v 2 ≤ 1 := carry_bounded v LV haV.2.2.1 2 (by omega)
  have thirdOut : nextColumns v LV 2 = 3 + 5 * E :=
    (vu.2 2 (by omega)).symm.trans prefixU.2.2.2
  have third := nongrowing_inverse v LV 2 (3 + 5 * E) haV (by omega)
    nongrowingV (by omega) (by omega) (by omega) thirdOut
  have thirdV : v 2 = 10 + (3 + 5 * E - carry v 2) / 2 := by
    simpa only [highTwo, Nat.mul_one] using third.1
  have highThree : carry v (LV - 3) = (3 + 5 * E - carry v 2) % 2 := by
    simpa only [Nat.reduceAdd] using third.2.1
  have lowThree : carry v 3 = 1 := by
    simpa only [Nat.reduceAdd, highTwo] using third.2.2
  have fourthOut : nextColumns v LV 3 = u 3 := (vu.2 3 (by omega)).symm
  have fourthTransition := folded_carry_transition v LV 3 (by omega) haV.2.2.2.1
  have indexFour : LV - 1 - 3 = LV - 4 := by omega
  have bitHighFour := carry_bounded v LV haV.2.2.1 (LV - 4) (by omega)
  have zeroCase : u 3 = 0 →
      v 3 = 9 ∧ carry v (LV - 4) = 1 ∧
      carry v (LV - 3) = 1 ∧ carry v 4 = 1 := by
    intro zeroU
    have high : carry v (LV - 3) = (v 3 + carry v (LV - 4)) / 10 := by
      simpa only [indexFour] using fourthTransition.2
    have output : 0 = (v 3 + 1) % 10 + (v 3 + carry v (LV - 4)) % 10 := by
      simpa only [fourthOut, zeroU, lowThree, indexFour] using
        (folded_emission_no_overflow v LV 3 (by omega) haV.2.2.2.1 nongrowingV)
    have row := zero_after_one_scalar (v 3) (carry v (LV - 4))
      (carry v (LV - 3)) (haV.2.2.1 3 (by omega)) bitHighFour high output
    have lowFour : carry v 4 = 1 := by
      calc
        carry v 4 = (v 3 + 1) / 10 := by
          simpa only [lowThree] using fourthTransition.1
        _ = 1 := row.2.2.2
    exact ⟨row.1, row.2.1, row.2.2.1, lowFour⟩
  have positiveCase : u 3 ≠ 0 →
      v 3 = 10 * carry v (LV - 3) + (u 3 - 1) / 2 ∧
      carry v (LV - 4) = (u 3 - 1) % 2 ∧
      carry v 4 = carry v (LV - 3) := by
    intro nonzeroU
    have positiveU : 1 ≤ u 3 := by omega
    have upperU : u 3 ≤ 17 := by omega
    have notNineU : u 3 ≠ 9 := by omega
    have row := nongrowing_inverse v LV 3 (u 3) haV (by omega) nongrowingV
      positiveU upperU notNineU fourthOut
    simpa only [lowThree, Nat.reduceAdd] using row
  have lowFour : carry v 4 = carry v (LV - 3) := by
    by_cases zeroU : u 3 = 0
    · have row := zeroCase zeroU
      omega
    · exact (positiveCase zeroU).2.2
  have zeroBranch : E = 0 → COneNongrowingEZeroData v s LV D := by
    intro zeroE
    have row := positiveCase (by omega)
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro zeroF
      exact ⟨by omega, by omega⟩
    · intro oneF
      have oneD : D = 1 := by
        by_cases zeroD : D = 0
        · have oneE := exceptional zeroD oneF
          omega
        · omega
      exact ⟨oneD, by omega, by omega⟩
  have oneBranch : E = 1 → COneNongrowingEOneData v s LV D := by
    intro oneE
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro zeroF
      have row := zeroCase (by omega)
      exact ⟨by omega, row.1, row.2.1⟩
    · intro oneF
      have row := positiveCase (by omega)
      exact ⟨by omega, by omega⟩
  have oneWidth : E = 1 → 8 ≤ LV := by
    intro oneE
    have row := oneBranch oneE
    by_contra short
    have seven : LV = 7 := by omega
    have central := haV.2.2.2.2 3 (by omega) (by omega)
    have highIndex : LV - 4 = 3 := by omega
    by_cases zeroF : carry s 4 = 0
    · have zeroRow := row.2.2.2.1 zeroF
      have fourthV := zeroRow.2.1
      omega
    · have oneF : carry s 4 = 1 := by omega
      have oneRow := row.2.2.2.2 oneF
      have reflected : carry v (LV - 4) = 1 := by
        simpa only [highIndex] using lowThree
      have zeroD : D = 0 := by omega
      have fourthV := oneRow.1
      omega
  have highWidth : carry s 4 = 1 → 8 ≤ LV := by
    intro oneF
    by_cases zeroE : E = 0
    · have row := (zeroBranch zeroE).2.2.2.2 oneF
      by_contra short
      have seven : LV = 7 := by omega
      have central := haV.2.2.2.2 3 (by omega) (by omega)
      have fourthV := row.2.1
      omega
    · exact oneWidth (by omega)
  exact ⟨whole, haV, vu, nongrowingV, width, fitV,
    ⟨by omega, headV, secondV, thirdV⟩, lowOne, bitTwo, lowThree,
    highOne, highTwo, highThree, lowFour, zeroBranch, oneBranch,
    oneWidth, highWidth⟩

def COneSecondFourteenOlderData
    (w v u s : Nat → Nat) (LW LV LU LS D E : Nat) : Prop :=
  COneOlderNongrowingData v u s LV LU LS D E ∧
  Admissible LW w ∧ PhysicalStep w v LW LV ∧ carry v 2 = 1 ∧
  carry w LW = 0 ∧ LW = LV ∧ 7 ≤ LW ∧
  Prefix w LW 1 7 (5 + E) ∧
  carry w 1 = 0 ∧ carry w 2 = 0 ∧ carry w 3 = 0 ∧
  carry w (LW - 1) = 0 ∧ carry w (LW - 2) = 0 ∧
  carry w (LW - 3) = 1

theorem physical_c_one_nongrowing_second_fourteen_older
    (w v u s : Nat → Nat) (LW LV LU LS D E : Nat)
    (haW : Admissible LW w) (wv : PhysicalStep w v LW LV)
    (data : COneOlderNongrowingData v u s LV LU LS D E)
    (oneSecond : carry v 2 = 1) :
    COneSecondFourteenOlderData w v u s LW LV LU LS D E := by
  have whole := data
  rcases data with ⟨incoming, _haV, _vu, _nongrowingV, _widthV, fitV,
    prefixV, _lowOneV, _bitTwoV, _lowThreeV,
    _highOneV, _highTwoV, _highThreeV, _lowFourV,
    _zeroBranch, _oneBranch, _oneWidth, _highWidth⟩
  have bitE : E ≤ 1 := incoming.1.2.1
  have fitW : 6 ≤ LW := by
    have width := wv.1
    unfold nextWidth at width
    split at width <;> omega
  have firstOut : nextColumns w LW 0 = 2 :=
    (wv.2 0 (by omega)).symm.trans prefixV.2.1
  have secondValue : v 1 = 14 := by
    have value := prefixV.2.2.1
    omega
  have secondOut : nextColumns w LW 1 = 14 :=
    (wv.2 1 (by omega)).symm.trans secondValue
  have thirdValue : v 2 = 11 + 2 * E := by
    have value := prefixV.2.2.2
    omega
  have thirdOut : nextColumns w LW 2 = 11 + 2 * E :=
    (wv.2 2 (by omega)).symm.trans thirdValue
  have totalBit := carry_bounded w LW haW.2.2.1 LW (Nat.le_refl LW)
  have nongrowingW : carry w LW = 0 := by
    by_cases no : carry w LW = 0
    · exact no
    · have growsW : carry w LW = 1 := by omega
      have head := growing_head w LW 2 haW growsW (by decide) firstOut
      have bounds := growing_next_bounds w LW 0 2 haW (by omega) growsW
        (by omega)
        (by simp only [Nat.sub_zero, Nat.zero_add, growsW, head.2])
      have upper : nextColumns w LW 1 ≤ 12 := by
        simpa only [Nat.zero_add, Nat.reduceAdd] using bounds.2
      omega
  have sameWidth : LW = LV := by
    simpa only [nextWidth, nongrowingW, if_true] using wv.1.symm
  have fitSeven : 7 ≤ LW := by omega
  have zeroW : carry w 0 = 0 := rfl
  have first := nongrowing_inverse w LW 0 2 haW (by omega) nongrowingW
    (by decide) (by decide) (by decide) firstOut
  have firstW : w 0 = 1 := by
    simpa only [Nat.sub_zero, nongrowingW, zeroW, Nat.mul_zero,
      Nat.zero_add, Nat.reduceDiv] using first.1
  have highOne : carry w (LW - 1) = 0 := by
    simpa only [Nat.zero_add, zeroW, Nat.sub_zero, Nat.reduceMod] using first.2.1
  have lowOne : carry w 1 = 0 := by
    simpa only [Nat.zero_add, Nat.sub_zero, nongrowingW] using first.2.2
  have second := nongrowing_inverse w LW 1 14 haW (by omega) nongrowingW
    (by decide) (by decide) (by decide) secondOut
  have secondW : w 1 = 7 := by
    simpa only [highOne, lowOne, Nat.mul_zero, Nat.sub_zero,
      Nat.zero_add, Nat.reduceDiv] using second.1
  have highTwo : carry w (LW - 2) = 0 := by
    simpa only [Nat.reduceAdd, lowOne, Nat.sub_zero, Nat.reduceMod] using second.2.1
  have lowTwo : carry w 2 = 0 := by
    simpa only [Nat.reduceAdd, highOne] using second.2.2
  have third := nongrowing_inverse w LW 2 (11 + 2 * E) haW (by omega)
    nongrowingW (by omega) (by omega) (by omega) thirdOut
  have thirdW : w 2 = 5 + E := by
    have value := third.1
    omega
  have highThree : carry w (LW - 3) = 1 := by
    have value := third.2.1
    omega
  have lowThree : carry w 3 = 0 := by
    simpa only [Nat.reduceAdd, highTwo] using third.2.2
  exact ⟨whole, haW, wv, oneSecond, nongrowingW, sameWidth, fitSeven,
    ⟨by omega, firstW, secondW, thirdW⟩,
    lowOne, lowTwo, lowThree, highOne, highTwo, highThree⟩

def COneOlderNongrowingBranchesData
    (v u s : Nat → Nat) (LV LU LS D E : Nat) : Prop :=
  COneOlderData v u s LV LU LS D E ∧
  (carry v LV = 0 →
    COneOlderNongrowingData v u s LV LU LS D E ∧
    ∀ (w : Nat → Nat) (LW : Nat),
      Admissible LW w → PhysicalStep w v LW LV → carry v 2 = 1 →
      COneSecondFourteenOlderData w v u s LW LV LU LS D E)

theorem physical_c_one_older_nongrowing_branches
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) :
    COneOlderNongrowingBranchesData v u s LV LU LS D E := by
  have whole := physical_c_one_older v u s LV LU LS D E haV vu data
  refine ⟨whole, ?_⟩
  intro nongrowingV
  have row := physical_c_one_older_nongrowing
    v u s LV LU LS D E haV vu data nongrowingV
  refine ⟨row, ?_⟩
  intro w LW haW wv oneSecond
  exact physical_c_one_nongrowing_second_fourteen_older
    w v u s LW LV LU LS D E haW wv row oneSecond

end Direct196Nongrowth.FourteenEighteenNineSeventeenCOneNongrowing

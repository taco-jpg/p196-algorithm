import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
Two genuine predecessor edges constrain the fourth coefficient of an actual2/13/11 row.
Both growth splits are derived from actual canonical predecessors.
The full intermediate1/6/15 record, true reflected carries, and image-fourth0 remain explicit.
SOURCE_ONLY_UNCOMPILED. No projected-prefix occurrence or finite search is used.
-/
namespace Direct196Nongrowth.KFourTwoThirteenElevenFourthCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def TenFiveNineIncomingPorts (p q : Nat → Nat) (K : Nat) : Prop :=
  p 0 = 10 ∧ p 1 = 5 ∧ p 2 = 9 ∧
    carry p 1 = 1 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
    backCarry p K 1 = 0 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
    backCarry p K 4 ≤ 1 ∧ 9 ≤ p 3 ∧ carry p 4 = p 3 / 10 ∧
    q 3 + 10 * carry p 4 = p 3 ∧ q 3 ≤ 9 ∧
    (q 3 = 9 → p 3 = 9 ∧ backCarry p K 4 = 1)

#print axioms TenFiveNineIncomingPorts

def OneSixFifteenIncomingPorts (p q : Nat → Nat) (K : Nat) : Prop :=
  p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 15 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
    backCarry p K 1 = 0 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
    backCarry p K 4 ≤ 1 ∧ 9 ≤ p 3 ∧ carry p 4 = (p 3 + 1) / 10 ∧
    q 3 + 10 * (carry p 4 + 1) = 2 * p 3 + 1 + backCarry p K 4

#print axioms OneSixFifteenIncomingPorts

def GenuineOneSixFifteenIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K + 1 = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 1 ∧
    TenFiveNineIncomingPorts (columnSum c K) (columnSum a H) K

#print axioms GenuineOneSixFifteenIncoming

def GenuineTwoThirteenElevenIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    OneSixFifteenIncomingPorts (columnSum c K) (columnSum a H) K ∧
    GenuineOneSixFifteenIncoming (k - 1) K c ∧
    columnSum c K 3 = 9 ∧ carry (columnSum c K) 4 = 1 ∧
    backCarry (columnSum c K) K 4 = 1 ∧ columnSum a H 3 = 0

#print axioms GenuineTwoThirteenElevenIncoming

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing (p q : Nat → Nat) (K i : Nat)
    (ha : Admissible K p) (hNG : carry p K = 0)
    (hm : ∀ j, j < K → nextColumns p K j = q j) (hi : i < K) :
    q i + 10 * (carry p (i + 1) + backCarry p K i) =
      2 * p i + carry p i + backCarry p K (i + 1) := by
  have h := next_column_no_overflow p K i hi ha.2.2.2.1 hNG
  have idx : K - (i + 1) = K - 1 - i := by omega
  simpa only [hm i hi, backCarry, idx] using h

private theorem growing (p q : Nat → Nat) (K i : Nat)
    (ha : Admissible K p) (hGrow : carry p K = 1)
    (hm : ∀ j, j < K + 1 → nextColumns p K j = q j)
    (hi0 : 0 < i) (hi : i < K) :
    q i + 10 * (carry p (i + 1) + backCarry p K (i - 1)) =
      p i + p (i - 1) + carry p i + backCarry p K i := by
  have h := next_column_overflow_interior p K i hi0 hi ha.2.2.2.1 hGrow
  have idx : K - (i - 1) = K - i + 1 := by omega
  simpa only [hm i (by omega), backCarry, idx] using h

private theorem growing_outer_two_second_le_eleven
    (p : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 2 ≤ K)
    (hGrow : carry p K = 1) (h0 : nextColumns p K 0 = 2) :
    nextColumns p K 1 ≤ 11 := by
  have cOne := carry_bounded p K ha.2.2.1 1 (by omega)
  have bOne := backCarry_bounded p K 1 ha.2.2.1
  have bZero : backCarry p K 0 = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have pZeroBound := ha.2.2.1 0 (by omega)
  have pOneBound := ha.2.2.1 1 (by omega)
  have eZero := next_column_overflow_outer p K (by omega) hGrow
  rw [h0] at eZero
  have rZero := backward p K 0 ha (by omega)
  simp only [Nat.reduceAdd] at rZero
  have pZero : p 0 = 11 := by omega
  have cOneEq : carry p 1 = 1 := by omega
  have cTwo : carry p 2 = (p 1 + 1) / 10 := by
    change (p 1 + carry p 1) / 10 = (p 1 + 1) / 10
    rw [cOneEq]
  have eOne := next_column_overflow_interior p K 1 (by decide)
    (by omega) ha.2.2.2.1 hGrow
  have idx : K - 1 + 1 = K := by omega
  simp only [Nat.reduceAdd, Nat.reduceSub, idx, hGrow] at eOne
  have bOneDef : carry p (K - 1) = backCarry p K 1 := rfl
  rw [bOneDef] at eOne
  omega

private theorem nongrowing_outer_one_impossible
    (p : Nat → Nat) (K : Nat) (ha : Admissible K p)
    (hNG : carry p K = 0) (h0 : nextColumns p K 0 = 1) : False := by
  have positive := ha.2.1
  have bZero : backCarry p K 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hNG
  have rZero := backward p K 0 ha ha.1
  simp only [Nat.reduceAdd] at rZero
  have cOne : carry p 1 = p 0 / 10 := rfl
  have cOneZero : carry p 1 = 0 := by omega
  have eZero := next_column_no_overflow p K 0 ha.1 ha.2.2.2.1 hNG
  have cZero : carry p 0 = 0 := rfl
  simp only [Nat.reduceAdd, Nat.sub_zero, hNG, cZero, cOneZero, h0] at eZero
  omega

private theorem growing_one_six_fifteen_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hGrow : carry p K = 1)
    (hm : ∀ i, i < K + 1 → nextColumns p K i = q i)
    (h0 : q 0 = 1) (h1 : q 1 = 6) (h2 : q 2 = 15) :
    TenFiveNineIncomingPorts p q K := by
  have positive := ha.2.1
  have cOneBound := carry_bounded p K ha.2.2.1 1 (by omega)
  have bOne := backCarry_bounded p K 1 ha.2.2.1
  have bTwo := backCarry_bounded p K 2 ha.2.2.1
  have bThree := backCarry_bounded p K 3 ha.2.2.1
  have bFour := backCarry_bounded p K 4 ha.2.2.1
  have pOneBound := ha.2.2.1 1 (by omega)
  have pTwoBound := ha.2.2.1 2 (by omega)
  have pThreeBound := ha.2.2.1 3 (by omega)
  have bZero : backCarry p K 0 = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have eZero := next_column_overflow_outer p K ha.1 hGrow
  rw [hm 0 (by omega), h0] at eZero
  have first : p 0 = 10 ∧ carry p 1 = 1 := by
    exact ⟨by omega, by omega⟩
  have eOne := growing p q K 1 ha hGrow hm (by decide) (by omega)
  have eTwo := growing p q K 2 ha hGrow hm (by decide) (by omega)
  have eThree := growing p q K 3 ha hGrow hm (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at eOne eTwo eThree
  have rOne := backward p K 1 ha (by omega)
  simp only [Nat.reduceAdd] at rOne
  have cTwo : carry p 2 = (p 1 + 1) / 10 := by
    change (p 1 + carry p 1) / 10 = (p 1 + 1) / 10
    rw [first.2]
  have secondCases :
      (p 1 = 5 ∧ carry p 2 = 0 ∧ backCarry p K 1 = 0) ∨
      (p 1 = 14 ∧ carry p 2 = 1 ∧ backCarry p K 1 = 1) := by omega
  have second : p 1 = 5 ∧ carry p 2 = 0 ∧ backCarry p K 1 = 0 := by
    rcases secondCases with hFive | hFourteen
    · exact hFive
    · have cThree : carry p 3 = (p 2 + 1) / 10 := by
        change (p 2 + carry p 2) / 10 = (p 2 + 1) / 10
        rw [hFourteen.2.1]
      omega
  have cThree : carry p 3 = p 2 / 10 := by
    change (p 2 + carry p 2) / 10 = p 2 / 10
    rw [second.2.1, Nat.add_zero]
  have third : p 2 = 9 ∧ carry p 3 = 0 ∧ backCarry p K 2 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have backThree : backCarry p K 3 = 1 := by omega
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have lower : 9 ≤ p 3 := by omega
  have cFour : carry p 4 = p 3 / 10 := by
    change (p 3 + carry p 3) / 10 = p 3 / 10
    rw [third.2.1, Nat.add_zero]
  have balance : q 3 + 10 * carry p 4 = p 3 := by omega
  have upper : q 3 ≤ 9 := by omega
  refine ⟨first.1, second.1, third.1, first.2, second.2.1, third.2.1,
    second.2.2, third.2.2, backThree, bFour, lower, cFour, balance, upper, ?_⟩
  intro hNine
  exact ⟨by omega, by omega⟩

private theorem nongrowing_two_thirteen_eleven_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hNG : carry p K = 0)
    (hm : ∀ i, i < K → nextColumns p K i = q i)
    (h0 : q 0 = 2) (h1 : q 1 = 13) (h2 : q 2 = 11) :
    OneSixFifteenIncomingPorts p q K := by
  have cZero : carry p 0 = 0 := rfl
  have bZero : backCarry p K 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hNG
  have bOne := backCarry_bounded p K 1 ha.2.2.1
  have bTwo := backCarry_bounded p K 2 ha.2.2.1
  have bThree := backCarry_bounded p K 3 ha.2.2.1
  have bFour := backCarry_bounded p K 4 ha.2.2.1
  have pZeroBound := ha.2.2.1 0 (by omega)
  have pOneBound := ha.2.2.1 1 (by omega)
  have pTwoBound := ha.2.2.1 2 (by omega)
  have pThreeBound := ha.2.2.1 3 (by omega)
  have eZero := nongrowing p q K 0 ha hNG hm (by omega)
  have eOne := nongrowing p q K 1 ha hNG hm (by omega)
  have eTwo := nongrowing p q K 2 ha hNG hm (by omega)
  have eThree := nongrowing p q K 3 ha hNG hm (by omega)
  simp only [Nat.reduceAdd] at eZero eOne eTwo eThree
  have cOne : carry p 1 = p 0 / 10 := rfl
  have first : p 0 = 1 ∧ carry p 1 = 0 ∧ backCarry p K 1 = 0 := by
    exact ⟨by omega, by omega, by omega⟩
  have rOne := backward p K 1 ha (by omega)
  simp only [Nat.reduceAdd] at rOne
  have cTwo : carry p 2 = p 1 / 10 := by
    change (p 1 + carry p 1) / 10 = p 1 / 10
    rw [first.2.1, Nat.add_zero]
  have second : p 1 = 6 ∧ carry p 2 = 0 ∧ backCarry p K 2 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have cThree : carry p 3 = p 2 / 10 := by
    change (p 2 + carry p 2) / 10 = p 2 / 10
    rw [second.2.1, Nat.add_zero]
  have third : p 2 = 15 ∧ carry p 3 = 1 ∧ backCarry p K 3 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have lower : 9 ≤ p 3 := by omega
  have cFour : carry p 4 = (p 3 + 1) / 10 := by
    change (p 3 + carry p 3) / 10 = (p 3 + 1) / 10
    rw [third.2.1]
  have balance : q 3 + 10 * (carry p 4 + 1) =
      2 * p 3 + 1 + backCarry p K 4 := by omega
  exact ⟨first.1, second.1, third.1, first.2.1, second.2.1, third.2.1,
    first.2.2, second.2.2, third.2.2, bFour, lower, cFour, balance⟩

theorem actual_one_six_fifteen_incoming
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 1)
    (h1 : columnSum a H 1 = 6)
    (h2 : columnSum a H 2 = 15) :
    GenuineOneSixFifteenIncoming k H a := by
  obtain ⟨d, L, hd, hLower, _hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hHL : H = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) a H ha).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d L hd)
  have hH4 : 4 ≤ H := by omega
  clear hHL
  have hTarget := NormalizationBridge.canonical_admissible _ _ _ ha
  have hH : 5 ≤ H := by
    by_cases hFour : H = 4
    · have hs := hTarget.2.2.2.1 1 (by omega)
      have idx : H - 1 - 1 = 2 := by omega
      rw [idx, h1, h2] at hs
      omega
    · omega
  obtain ⟨c, K, hc, hWidth, hColumns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns k H a (by omega) ha
  have hClock : k - 1 + 1 = k := by omega
  have hStep : step (orbit 196 (k - 1)) = orbit 196 k := by
    simpa only [hClock] using
      (show step (orbit 196 (k - 1)) = orbit 196 (k - 1 + 1) from rfl)
  have hDigits := canonical_step_digits
    (orbit 196 (k - 1)) (orbit 196 k) K H c a hc ha hStep
  have hAd := NormalizationBridge.canonical_admissible _ _ _ hc
  rcases actual_overflow_cases c K hc.2.1 with hNG | hGrow
  · have hHead : nextColumns (columnSum c K) K 0 = 1 :=
      (hColumns 0 (by omega)).trans h0
    exact False.elim
      (nongrowing_outer_one_impossible (columnSum c K) K hAd hNG hHead)
  · have hKH : K + 1 = H := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hWidth
    have hK : 4 ≤ K := by omega
    have hMap : ∀ i, i < K + 1 →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    have hPorts := growing_one_six_fifteen_ports
      (columnSum c K) (columnSum a H) K hAd hK hGrow hMap h0 h1 h2
    exact ⟨c, K, hc, hStep, hDigits, hKH, hK, hGrow, hPorts⟩

#print axioms actual_one_six_fifteen_incoming

theorem actual_two_thirteen_eleven_incoming
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 2)
    (h1 : columnSum a H 1 = 13)
    (h2 : columnSum a H 2 = 11) :
    GenuineTwoThirteenElevenIncoming k H a := by
  obtain ⟨d, L, hd, hLower, _hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hHL : H = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) a H ha).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d L hd)
  have hH : 4 ≤ H := by omega
  clear hHL
  obtain ⟨c, K, hc, hWidth, hColumns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns k H a (by omega) ha
  have hClock : k - 1 + 1 = k := by omega
  have hStep : step (orbit 196 (k - 1)) = orbit 196 k := by
    simpa only [hClock] using
      (show step (orbit 196 (k - 1)) = orbit 196 (k - 1 + 1) from rfl)
  have hDigits := canonical_step_digits
    (orbit 196 (k - 1)) (orbit 196 k) K H c a hc ha hStep
  have hAd := NormalizationBridge.canonical_admissible _ _ _ hc
  rcases actual_overflow_cases c K hc.2.1 with hNG | hGrow
  · have hKH : K = H := by
      simpa only [nextWidth, hNG, if_true] using hWidth
    have hK : 4 ≤ K := by omega
    have hMap : ∀ i, i < K →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    have hPorts := nongrowing_two_thirteen_eleven_ports
      (columnSum c K) (columnSum a H) K hAd hK hNG hMap h0 h1 h2
    have hEarlier := actual_one_six_fifteen_incoming (k - 1) K c (by omega)
      hc hPorts.1 hPorts.2.1 hPorts.2.2.1
    have hUpper : columnSum c K 3 ≤ 9 := by
      rcases hEarlier with ⟨e, N, he, hStepE, hDigitsE, hNK, hN, hGrowE, hEarlierPorts⟩
      rcases hEarlierPorts with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hUpper, _⟩
      exact hUpper
    have hFixed :
        columnSum c K 3 = 9 ∧ carry (columnSum c K) 4 = 1 ∧
          backCarry (columnSum c K) K 4 = 1 ∧ columnSum a H 3 = 0 := by
      rcases hPorts with
        ⟨_, _, _, _, _, _, _, _, hBackThree, hBackFour, hLowerThree,
          hCarryFour, hBalance⟩
      have hReflected := backward (columnSum c K) K 3 hAd (by omega)
      simp only [Nat.reduceAdd] at hReflected
      exact ⟨by omega, by omega, by omega, by omega⟩
    exact ⟨c, K, hc, hStep, hDigits, hKH, hK, hNG, hPorts, hEarlier, hFixed⟩
  · have hKH : K + 1 = H := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hWidth
    have hK : 2 ≤ K := by omega
    have hHead : nextColumns (columnSum c K) K 0 = 2 :=
      (hColumns 0 (by omega)).trans h0
    have hSecond := growing_outer_two_second_le_eleven
      (columnSum c K) K hAd hK hGrow hHead
    have hThirteen : nextColumns (columnSum c K) K 1 = 13 :=
      (hColumns 1 (by omega)).trans h1
    omega

#print axioms actual_two_thirteen_eleven_incoming

end Direct196Nongrowth.KFourTwoThirteenElevenFourthCore

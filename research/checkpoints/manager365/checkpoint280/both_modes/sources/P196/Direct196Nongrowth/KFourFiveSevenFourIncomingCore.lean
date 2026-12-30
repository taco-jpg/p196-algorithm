import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
Actual predecessor split of the SAME paired prefix5/7/4.
Both genuine modes and complete fourth-column correlations are retained.
Projected TripleCycles/FwdW3 data supplies no actual witness or exclusion.
SOURCE_ONLY_UNCOMPILED. No finite classifier or closure is regenerated.
-/
namespace Direct196Nongrowth.KFourFiveSevenFourIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def TwoThirteenElevenIncomingPorts (p q : Nat → Nat) (K : Nat) : Prop :=
  p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 11 ∧
    carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 1 ∧
    backCarry p K 1 = 1 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
    9 ≤ p 3 ∧ carry p 4 = 1 ∧ backCarry p K 4 ≤ 1 ∧
    q 3 + 19 = 2 * p 3 + backCarry p K 4 ∧
    (q 3 = 9 → p 3 = 14 ∧ backCarry p K 4 = 0) ∧
    (q 3 = 11 → p 3 = 15 ∧ backCarry p K 4 = 0) ∧
    (q 3 = 12 → p 3 = 15 ∧ backCarry p K 4 = 1) ∧
    (q 3 = 14 → p 3 = 16 ∧ backCarry p K 4 = 1)

#print axioms TwoThirteenElevenIncomingPorts

def FourteenTwoElevenIncomingPorts (p q : Nat → Nat) (K : Nat) : Prop :=
  p 0 = 14 ∧ carry p 1 = 1 ∧
    ((p 1 = 2 ∧ carry p 2 = 0 ∧ backCarry p K 1 = 0) ∨
      (p 1 = 11 ∧ carry p 2 = 1 ∧ backCarry p K 1 = 1)) ∧
    ((p 2 = 2 ∧ carry p 3 = 0 ∧ backCarry p K 2 = 0) ∨
      (p 2 = 11 ∧ carry p 3 = 1 ∧ backCarry p K 2 = 1)) ∧
    backCarry p K 3 ≤ 1 ∧ backCarry p K 4 ≤ 1 ∧
    backCarry p K 3 = (p 3 + backCarry p K 4) / 10 ∧
    carry p 4 = (p 3 + carry p 3) / 10 ∧
    q 3 + 10 * carry p 4 = p 3 + 2 + backCarry p K 3 ∧ q 3 ≤ 12 ∧
    (q 3 = 9 →
      (p 3 = 7 ∧ carry p 4 = 0 ∧ backCarry p K 3 = 0) ∨
      (p 3 = 16 ∧ carry p 4 = 1 ∧ backCarry p K 3 = 1)) ∧
    (q 3 = 11 →
      (p 3 = 9 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 3 = 0 ∧ backCarry p K 4 = 0) ∨
      (p 3 = 18 ∧ carry p 4 = 1 ∧ backCarry p K 3 = 1)) ∧
    (q 3 = 12 →
      p 3 = 9 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 3 = 1 ∧ backCarry p K 4 = 1)

#print axioms FourteenTwoElevenIncomingPorts

def GenuineFiveSevenFourIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧
    ((K = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum c K) (columnSum a H) K) ∨
      (K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K))

#print axioms GenuineFiveSevenFourIncoming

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

private theorem nongrowing_five_seven_four_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hNG : carry p K = 0)
    (hm : ∀ i, i < K → nextColumns p K i = q i)
    (h0 : q 0 = 5) (h1 : q 1 = 7) (h2 : q 2 = 4) :
    TwoThirteenElevenIncomingPorts p q K := by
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
  have rZero := backward p K 0 ha (by omega)
  simp only [Nat.reduceAdd] at rZero
  have cOne : carry p 1 = p 0 / 10 := rfl
  have first : p 0 = 2 ∧ carry p 1 = 0 ∧ backCarry p K 1 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rOne := backward p K 1 ha (by omega)
  simp only [Nat.reduceAdd] at rOne
  have cTwo : carry p 2 = p 1 / 10 := by
    change (p 1 + carry p 1) / 10 = p 1 / 10
    rw [first.2.1, Nat.add_zero]
  have second : p 1 = 13 ∧ carry p 2 = 1 ∧ backCarry p K 2 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have cThree : carry p 3 = (p 2 + 1) / 10 := by
    change (p 2 + carry p 2) / 10 = (p 2 + 1) / 10
    rw [second.2.1]
  have third : p 2 = 11 ∧ carry p 3 = 1 ∧ backCarry p K 3 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have cFour : carry p 4 = (p 3 + 1) / 10 := by
    change (p 3 + carry p 3) / 10 = (p 3 + 1) / 10
    rw [third.2.1]
  have lower : 9 ≤ p 3 := by omega
  have forwardFour : carry p 4 = 1 := by omega
  have balance : q 3 + 19 = 2 * p 3 + backCarry p K 4 := by omega
  refine ⟨first.1, second.1, third.1, first.2.1, second.2.1, third.2.1,
    first.2.2, second.2.2, third.2.2, lower, forwardFour, bFour, balance,
    ?_, ?_, ?_, ?_⟩
  · intro hNine
    exact ⟨by omega, by omega⟩
  · intro hEleven
    exact ⟨by omega, by omega⟩
  · intro hTwelve
    exact ⟨by omega, by omega⟩
  · intro hFourteen
    exact ⟨by omega, by omega⟩

private theorem growing_fourth
    (u v c b d e : Nat)
    (hu : u ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1) (hd : d ≤ 1)
    (hr : b = (u + d) / 10) (hf : e = (u + c) / 10)
    (he : v + 10 * e = u + 2 + b) :
    v ≤ 12 ∧
    (v = 9 → (u = 7 ∧ e = 0 ∧ b = 0) ∨ (u = 16 ∧ e = 1 ∧ b = 1)) ∧
    (v = 11 →
      (u = 9 ∧ c = 0 ∧ e = 0 ∧ b = 0 ∧ d = 0) ∨
      (u = 18 ∧ e = 1 ∧ b = 1)) ∧
    (v = 12 → u = 9 ∧ c = 0 ∧ e = 0 ∧ b = 1 ∧ d = 1) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro hNine
    by_cases hLow : u ≤ 9
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · intro hEleven
    by_cases hLow : u ≤ 9
    · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · intro hTwelve
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem growing_five_seven_four_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hGrow : carry p K = 1)
    (hm : ∀ i, i < K + 1 → nextColumns p K i = q i)
    (h0 : q 0 = 5) (h1 : q 1 = 7) (h2 : q 2 = 4) :
    FourteenTwoElevenIncomingPorts p q K := by
  have bZero : backCarry p K 0 = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have bOne := backCarry_bounded p K 1 ha.2.2.1
  have bTwo := backCarry_bounded p K 2 ha.2.2.1
  have bThree := backCarry_bounded p K 3 ha.2.2.1
  have bFour := backCarry_bounded p K 4 ha.2.2.1
  have pZeroBound := ha.2.2.1 0 (by omega)
  have pOneBound := ha.2.2.1 1 (by omega)
  have pTwoBound := ha.2.2.1 2 (by omega)
  have pThreeBound := ha.2.2.1 3 (by omega)
  have eZero := next_column_overflow_outer p K ha.1 hGrow
  rw [hm 0 (by omega), h0] at eZero
  have rZero := backward p K 0 ha (by omega)
  simp only [Nat.reduceAdd] at rZero
  have first : p 0 = 14 ∧ carry p 1 = 1 := by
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
  have second :
      (p 1 = 2 ∧ carry p 2 = 0 ∧ backCarry p K 1 = 0) ∨
      (p 1 = 11 ∧ carry p 2 = 1 ∧ backCarry p K 1 = 1) := by omega
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have cThree : carry p 3 = (p 2 + carry p 2) / 10 := rfl
  have third :
      (p 2 = 2 ∧ carry p 3 = 0 ∧ backCarry p K 2 = 0) ∨
      (p 2 = 11 ∧ carry p 3 = 1 ∧ backCarry p K 2 = 1) := by
    rcases second with hTwo | hEleven <;> omega
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have cFour : carry p 4 = (p 3 + carry p 3) / 10 := rfl
  have cThreeBound := carry_bounded p K ha.2.2.1 3 (by omega)
  have balance : q 3 + 10 * carry p 4 = p 3 + 2 + backCarry p K 3 := by
    rcases third with hTwo | hEleven <;> omega
  have hFourth := growing_fourth (p 3) (q 3) (carry p 3)
    (backCarry p K 3) (backCarry p K 4) (carry p 4)
    pThreeBound cThreeBound bThree bFour rThree cFour balance
  exact ⟨first.1, first.2, second, third, bThree, bFour, rThree, cFour,
    balance, hFourth.1, hFourth.2.1, hFourth.2.2.1, hFourth.2.2.2⟩

theorem actual_five_seven_four_incoming
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 5)
    (h1 : columnSum a H 1 = 7)
    (h2 : columnSum a H 2 = 4) :
    GenuineFiveSevenFourIncoming k H a := by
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
  refine ⟨c, K, hc, hStep, hDigits, ?_⟩
  rcases actual_overflow_cases c K hc.2.1 with hNG | hGrow
  · have hKH : K = H := by
      simpa only [nextWidth, hNG, if_true] using hWidth
    have hK : 4 ≤ K := by omega
    have hMap : ∀ i, i < K →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    have hPorts := nongrowing_five_seven_four_ports
      (columnSum c K) (columnSum a H) K hAd hK hNG hMap h0 h1 h2
    exact Or.inl ⟨hKH, hK, hNG, hPorts⟩
  · have hKH : K + 1 = H := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hWidth
    have hK : 4 ≤ K := by omega
    have hMap : ∀ i, i < K + 1 →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    have hPorts := growing_five_seven_four_ports
      (columnSum c K) (columnSum a H) K hAd hK hGrow hMap h0 h1 h2
    exact Or.inr ⟨hKH, hK, hGrow, hPorts⟩

#print axioms actual_five_seven_four_incoming

end Direct196Nongrowth.KFourFiveSevenFourIncomingCore

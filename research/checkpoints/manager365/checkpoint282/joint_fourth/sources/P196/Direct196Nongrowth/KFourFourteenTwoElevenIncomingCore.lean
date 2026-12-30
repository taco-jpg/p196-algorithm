import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
Genuine predecessor of the SAME actual head14 row with second/third in2 or11.
The outer overflow equation excludes growth; all four nongrowing prefix cases remain.
Exact fourth/reflected ports yield the mixed2/11 upper17 bound and the third11/fourth18 correlation.
SOURCE_ONLY_UNCOMPILED. No projected table, seed, or classifier is regenerated.
-/
namespace Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def SevenIncomingCases (p q : Nat → Nat) (K : Nat) : Prop :=
  (q 1 = 2 ∧ q 2 = 2 ∧ p 1 = 1 ∧ p 2 = 1 ∧
      carry p 3 = 0 ∧ backCarry p K 2 = 0 ∧ backCarry p K 3 = 0) ∨
  (q 1 = 2 ∧ q 2 = 11 ∧ p 1 = 1 ∧ p 2 = 5 ∧
      carry p 3 = 0 ∧ backCarry p K 2 = 0 ∧ backCarry p K 3 = 1) ∨
  (q 1 = 11 ∧ q 2 = 2 ∧ p 1 = 5 ∧ p 2 = 11 ∧
      carry p 3 = 1 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 0) ∨
  (q 1 = 11 ∧ q 2 = 11 ∧ p 1 = 5 ∧ p 2 = 15 ∧
      carry p 3 = 1 ∧ backCarry p K 2 = 1 ∧ backCarry p K 3 = 1)

#print axioms SevenIncomingCases

def SevenFourteenIncomingPorts (p q : Nat → Nat) (K : Nat) : Prop :=
  p 0 = 7 ∧ carry p 1 = 0 ∧ carry p 2 = 0 ∧ backCarry p K 1 = 0 ∧
    SevenIncomingCases p q K ∧ p 3 ≤ 18 ∧ backCarry p K 4 ≤ 1 ∧
    carry p 4 = (p 3 + carry p 3) / 10 ∧
    backCarry p K 3 = (p 3 + backCarry p K 4) / 10 ∧
    q 3 + 10 * (carry p 4 + backCarry p K 3) =
      2 * p 3 + carry p 3 + backCarry p K 4 ∧
    (q 1 = 2 → q 2 = 11 → q 3 ≤ 17) ∧
    (q 2 = 11 → q 3 = 18 →
      q 1 = 11 ∧ p 1 = 5 ∧ p 2 = 15 ∧
        carry p 3 = 1 ∧ backCarry p K 3 = 1 ∧
        p 3 = 18 ∧ backCarry p K 4 = 1)

#print axioms SevenFourteenIncomingPorts

def GenuineFourteenTwoElevenIncoming (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    SevenFourteenIncomingPorts (columnSum c K) (columnSum a H) K

#print axioms GenuineFourteenTwoElevenIncoming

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

private theorem growing_outer_fourteen_impossible
    (p : Nat → Nat) (K : Nat) (ha : Admissible K p)
    (hGrow : carry p K = 1) (h0 : nextColumns p K 0 = 14) : False := by
  have hBound := ha.2.2.1 0 ha.1
  have hCarry : carry p 1 = p 0 / 10 := rfl
  have hColumn := next_column_overflow_outer p K ha.1 hGrow
  rw [h0] at hColumn
  omega

private theorem nongrowing_fourteen_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hNG : carry p K = 0)
    (hm : ∀ i, i < K → nextColumns p K i = q i)
    (h0 : q 0 = 14) (h1 : q 1 = 2 ∨ q 1 = 11)
    (h2 : q 2 = 2 ∨ q 2 = 11) :
    SevenFourteenIncomingPorts p q K := by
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
  have first : p 0 = 7 ∧ carry p 1 = 0 ∧ backCarry p K 1 = 0 := by
    exact ⟨by omega, by omega, by omega⟩
  have rOne := backward p K 1 ha (by omega)
  simp only [Nat.reduceAdd] at rOne
  have cTwo : carry p 2 = p 1 / 10 := by
    change (p 1 + carry p 1) / 10 = p 1 / 10
    rw [first.2.1, Nat.add_zero]
  have cTwoZero : carry p 2 = 0 := by omega
  have second :
      (q 1 = 2 ∧ p 1 = 1 ∧ carry p 2 = 0 ∧ backCarry p K 2 = 0) ∨
      (q 1 = 11 ∧ p 1 = 5 ∧ carry p 2 = 0 ∧ backCarry p K 2 = 1) := by
    rcases h1 with hTwo | hEleven
    · exact Or.inl ⟨hTwo, by omega, cTwoZero, by omega⟩
    · exact Or.inr ⟨hEleven, by omega, cTwoZero, by omega⟩
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have cThree : carry p 3 = p 2 / 10 := by
    change (p 2 + carry p 2) / 10 = p 2 / 10
    rw [cTwoZero, Nat.add_zero]
  have hCases : SevenIncomingCases p q K := by
    rcases second with hTwo | hEleven
    · rcases hTwo with ⟨hQ, hP, hC, hB⟩
      rcases h2 with hLow | hHigh
      · exact Or.inl ⟨hQ, hLow, hP, by omega, by omega, hB, by omega⟩
      · exact Or.inr (Or.inl ⟨hQ, hHigh, hP, by omega, by omega, hB, by omega⟩)
    · rcases hEleven with ⟨hQ, hP, hC, hB⟩
      rcases h2 with hLow | hHigh
      · exact Or.inr (Or.inr (Or.inl
          ⟨hQ, hLow, hP, by omega, by omega, hB, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨hQ, hHigh, hP, by omega, by omega, hB, by omega⟩))
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have cFour : carry p 4 = (p 3 + carry p 3) / 10 := rfl
  have hRestriction : q 1 = 2 → q 2 = 11 → q 3 ≤ 17 := by
    intro hQ1 hQ2
    rcases hCases with hAA | hAB | hBA | hBB
    · omega
    · rcases hAB with ⟨_, _, _, _, hC3, _, hB3⟩
      have lower : 9 ≤ p 3 := by omega
      have cFourZero : carry p 4 = p 3 / 10 := by
        simpa only [hC3, Nat.add_zero] using cFour
      omega
    · omega
    · omega
  have hHigh : q 2 = 11 → q 3 = 18 →
      q 1 = 11 ∧ p 1 = 5 ∧ p 2 = 15 ∧ carry p 3 = 1 ∧
        backCarry p K 3 = 1 ∧ p 3 = 18 ∧ backCarry p K 4 = 1 := by
    intro hQ2 hQ3
    have hQ1 : q 1 = 11 := by
      rcases h1 with hLow | hHigh
      · have hSmall := hRestriction hLow hQ2
        omega
      · exact hHigh
    rcases hCases with hAA | hAB | hBA | hBB
    · omega
    · omega
    · omega
    · rcases hBB with ⟨_, _, hP1, hP2, hC3, _, hB3⟩
      have lower : 9 ≤ p 3 := by omega
      have cFourOne : carry p 4 = 1 := by omega
      exact ⟨hQ1, hP1, hP2, hC3, hB3, by omega, by omega⟩
  exact ⟨first.1, first.2.1, cTwoZero, first.2.2, hCases, pThreeBound, bFour,
    cFour, rThree, eThree, hRestriction, hHigh⟩

theorem actual_fourteen_two_eleven_incoming
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 14)
    (h1 : columnSum a H 1 = 2 ∨ columnSum a H 1 = 11)
    (h2 : columnSum a H 2 = 2 ∨ columnSum a H 2 = 11) :
    GenuineFourteenTwoElevenIncoming k H a := by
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
    have hPorts := nongrowing_fourteen_ports
      (columnSum c K) (columnSum a H) K hAd hK hNG hMap h0 h1 h2
    exact ⟨c, K, hc, hStep, hDigits, hKH, hK, hNG, hPorts⟩
  · have hHead : nextColumns (columnSum c K) K 0 = 14 :=
      (hColumns 0 (by omega)).trans h0
    exact False.elim
      (growing_outer_fourteen_impossible (columnSum c K) K hAd hGrow hHead)

#print axioms actual_fourteen_two_eleven_incoming

end Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore

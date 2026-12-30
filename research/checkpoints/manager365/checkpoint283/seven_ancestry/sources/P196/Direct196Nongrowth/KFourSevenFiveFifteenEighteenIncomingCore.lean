import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
Actual incoming four-coordinate restrictions for the SAME7/5/15/18 row.
Both genuine predecessor modes are inspected before the true columns reject one.
The next nongrowing1/16 mode is rejected by the existing accepted image exclusion.
Three growing12/18 fourth-coordinate/carry alternatives remain explicit.
SOURCE_ONLY_UNCOMPILED. No projected-prefix occurrence or global contradiction is asserted.
-/
namespace Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def ThreeTwelveSeventeenEightPorts (p : Nat → Nat) (K : Nat) : Prop :=
  p 0 = 3 ∧ p 1 = 12 ∧ p 2 = 17 ∧ p 3 = 8 ∧
    carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
    backCarry p K 1 = 1 ∧ backCarry p K 2 = 1 ∧
    backCarry p K 3 = 0 ∧ backCarry p K 4 = 1

#print axioms ThreeTwelveSeventeenEightPorts

def TwelveEighteenForkPorts (p : Nat → Nat) (K : Nat) : Prop :=
  p 0 = 12 ∧ p 1 = 18 ∧ carry p 1 = 1 ∧ carry p 2 = 1 ∧
    backCarry p K 1 = 1 ∧ backCarry p K 4 ≤ 1 ∧
    carry p 4 = (p 3 + carry p 3) / 10 ∧
    backCarry p K 3 = (p 3 + backCarry p K 4) / 10 ∧
    8 + 10 * (carry p 4 + backCarry p K 2) =
      p 3 + p 2 + carry p 3 + backCarry p K 3 ∧
    ((p 2 = 8 ∧ p 3 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 2 = 0 ∧ backCarry p K 3 = 0) ∨
      (p 2 = 17 ∧ p 3 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
        backCarry p K 2 = 1 ∧ backCarry p K 3 = 0) ∨
      (p 2 = 17 ∧ p 3 = 9 ∧ carry p 3 = 1 ∧ carry p 4 = 1 ∧
        backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
        backCarry p K 4 = 1))

#print axioms TwelveEighteenForkPorts

def GenuineThreeTwelveSeventeenEightIncoming
    (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K + 1 = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 1 ∧
    TwelveEighteenForkPorts (columnSum c K) K

#print axioms GenuineThreeTwelveSeventeenEightIncoming

def GenuineSevenFiveFifteenEighteenIncoming
    (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
    carry (columnSum c K) K = 0 ∧
    ThreeTwelveSeventeenEightPorts (columnSum c K) K ∧
    GenuineThreeTwelveSeventeenEightIncoming (k - 1) K c

#print axioms GenuineSevenFiveFifteenEighteenIncoming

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

private theorem growing_seven_five_impossible
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 2 ≤ K)
    (hGrow : carry p K = 1)
    (hm : ∀ i, i < K + 1 → nextColumns p K i = q i)
    (h0 : q 0 = 7) (h1 : q 1 = 5) : False := by
  have bZero : backCarry p K 0 = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have bOne := backCarry_bounded p K 1 ha.2.2.1
  have pZeroBound := ha.2.2.1 0 (by omega)
  have pOneBound := ha.2.2.1 1 (by omega)
  have eZero := next_column_overflow_outer p K ha.1 hGrow
  rw [hm 0 (by omega), h0] at eZero
  have rZero := backward p K 0 ha (by omega)
  simp only [Nat.reduceAdd] at rZero
  have cOne : carry p 1 = p 0 / 10 := rfl
  have first : p 0 = 16 ∧ carry p 1 = 1 := by
    exact ⟨by omega, by omega⟩
  have eOne := growing p q K 1 ha hGrow hm (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at eOne
  have cTwo : carry p 2 = (p 1 + 1) / 10 := by
    change (p 1 + carry p 1) / 10 = (p 1 + 1) / 10
    rw [first.2]
  omega

private theorem nongrowing_seven_five_fifteen_eighteen_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hNG : carry p K = 0)
    (hm : ∀ i, i < K → nextColumns p K i = q i)
    (h0 : q 0 = 7) (h1 : q 1 = 5) (h2 : q 2 = 15) (h3 : q 3 = 18) :
    ThreeTwelveSeventeenEightPorts p K := by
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
  have first : p 0 = 3 ∧ carry p 1 = 0 ∧ backCarry p K 1 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rOne := backward p K 1 ha (by omega)
  simp only [Nat.reduceAdd] at rOne
  have cTwo : carry p 2 = p 1 / 10 := by
    change (p 1 + carry p 1) / 10 = p 1 / 10
    rw [first.2.1, Nat.add_zero]
  have second : p 1 = 12 ∧ carry p 2 = 1 ∧ backCarry p K 2 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have cThree : carry p 3 = (p 2 + 1) / 10 := by
    change (p 2 + carry p 2) / 10 = (p 2 + 1) / 10
    rw [second.2.1]
  have third : p 2 = 17 ∧ carry p 3 = 1 ∧ backCarry p K 3 = 0 := by
    exact ⟨by omega, by omega, by omega⟩
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have cFour : carry p 4 = (p 3 + 1) / 10 := by
    change (p 3 + carry p 3) / 10 = (p 3 + 1) / 10
    rw [third.2.1]
  have fourth : p 3 = 8 ∧ carry p 4 = 0 ∧ backCarry p K 4 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨first.1, second.1, third.1, fourth.1,
    first.2.1, second.2.1, third.2.1, fourth.2.1,
    first.2.2, second.2.2, third.2.2, fourth.2.2⟩

private theorem nongrowing_three_twelve_seventeen_eight_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hNG : carry p K = 0)
    (hm : ∀ i, i < K → nextColumns p K i = q i)
    (h0 : q 0 = 3) (h1 : q 1 = 12) (h2 : q 2 = 17) (h3 : q 3 = 8) :
    p 0 = 1 ∧ p 1 = 16 ∧ p 2 = 8 ∧ p 3 = 4 ∧
      carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
      backCarry p K 1 = 1 ∧ backCarry p K 2 = 0 ∧
      backCarry p K 3 = 0 ∧ backCarry p K 4 = 0 := by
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
  have first : p 0 = 1 ∧ carry p 1 = 0 ∧ backCarry p K 1 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rOne := backward p K 1 ha (by omega)
  simp only [Nat.reduceAdd] at rOne
  have cTwo : carry p 2 = p 1 / 10 := by
    change (p 1 + carry p 1) / 10 = p 1 / 10
    rw [first.2.1, Nat.add_zero]
  have second : p 1 = 16 ∧ carry p 2 = 1 ∧ backCarry p K 2 = 0 := by
    exact ⟨by omega, by omega, by omega⟩
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have cThree : carry p 3 = (p 2 + 1) / 10 := by
    change (p 2 + carry p 2) / 10 = (p 2 + 1) / 10
    rw [second.2.1]
  have third : p 2 = 8 ∧ carry p 3 = 0 ∧ backCarry p K 3 = 0 := by
    exact ⟨by omega, by omega, by omega⟩
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have cFour : carry p 4 = p 3 / 10 := by
    change (p 3 + carry p 3) / 10 = p 3 / 10
    rw [third.2.1, Nat.add_zero]
  have fourth : p 3 = 4 ∧ carry p 4 = 0 ∧ backCarry p K 4 = 0 := by
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨first.1, second.1, third.1, fourth.1,
    first.2.1, second.2.1, third.2.1, fourth.2.1,
    first.2.2, second.2.2, third.2.2, fourth.2.2⟩

private theorem growing_three_twelve_seventeen_eight_ports
    (p q : Nat → Nat) (K : Nat) (ha : Admissible K p) (hK : 4 ≤ K)
    (hGrow : carry p K = 1)
    (hm : ∀ i, i < K + 1 → nextColumns p K i = q i)
    (h0 : q 0 = 3) (h1 : q 1 = 12) (h2 : q 2 = 17) (h3 : q 3 = 8) :
    TwelveEighteenForkPorts p K := by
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
  have cOne : carry p 1 = p 0 / 10 := rfl
  have first : p 0 = 12 ∧ carry p 1 = 1 := by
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
  have second : p 1 = 18 ∧ carry p 2 = 1 ∧ backCarry p K 1 = 1 := by
    exact ⟨by omega, by omega, by omega⟩
  have rTwo := backward p K 2 ha (by omega)
  simp only [Nat.reduceAdd] at rTwo
  have cThree : carry p 3 = (p 2 + 1) / 10 := by
    change (p 2 + carry p 2) / 10 = (p 2 + 1) / 10
    rw [second.2.1]
  have third :
      (p 2 = 8 ∧ carry p 3 = 0 ∧ backCarry p K 2 = 0) ∨
      (p 2 = 17 ∧ carry p 3 = 1 ∧ backCarry p K 2 = 1) := by
    by_cases hLow : p 2 ≤ 8
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  have rThree := backward p K 3 ha (by omega)
  simp only [Nat.reduceAdd] at rThree
  have cFour : carry p 4 = (p 3 + carry p 3) / 10 := rfl
  have balance : 8 + 10 * (carry p 4 + backCarry p K 2) =
      p 3 + p 2 + carry p 3 + backCarry p K 3 := by omega
  have forks :
      (p 2 = 8 ∧ p 3 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
        backCarry p K 2 = 0 ∧ backCarry p K 3 = 0) ∨
      (p 2 = 17 ∧ p 3 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
        backCarry p K 2 = 1 ∧ backCarry p K 3 = 0) ∨
      (p 2 = 17 ∧ p 3 = 9 ∧ carry p 3 = 1 ∧ carry p 4 = 1 ∧
        backCarry p K 2 = 1 ∧ backCarry p K 3 = 1 ∧
        backCarry p K 4 = 1) := by
    rcases third with hEight | hSeventeen
    · exact Or.inl ⟨hEight.1, by omega, hEight.2.1, by omega, hEight.2.2, by omega⟩
    · by_cases hZero : p 3 = 0
      · exact Or.inr (Or.inl
          ⟨hSeventeen.1, hZero, hSeventeen.2.1, by omega, hSeventeen.2.2, by omega⟩)
      · exact Or.inr (Or.inr
          ⟨hSeventeen.1, by omega, hSeventeen.2.1, by omega,
            hSeventeen.2.2, by omega, by omega⟩)
  exact ⟨first.1, second.1, first.2, second.2.1, second.2.2,
    bFour, cFour, rThree, balance, forks⟩

theorem actual_three_twelve_seventeen_eight_incoming
    (k H : Nat) (a : Nat → Nat) (hk : 3 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 3) (h1 : columnSum a H 1 = 12)
    (h2 : columnSum a H 2 = 17) (h3 : columnSum a H 3 = 8) :
    GenuineThreeTwelveSeventeenEightIncoming k H a := by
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
    · have hs := hTarget.2.2.2.1 0 (by omega)
      have idx : H - 1 - 0 = 3 := by omega
      rw [idx, h0, h3] at hs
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
  · have hKH : K = H := by
      simpa only [nextWidth, hNG, if_true] using hWidth
    have hK : 4 ≤ K := by omega
    have hMap : ∀ i, i < K →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    have hPorts := nongrowing_three_twelve_seventeen_eight_ports
      (columnSum c K) (columnSum a H) K hAd hK hNG hMap h0 h1 h2 h3
    have hPreviousClock : (k - 1) - 1 + 1 = k - 1 := by omega
    have hPreviousStep :
        step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) := by
      simpa only [hPreviousClock] using
        (show step (orbit 196 ((k - 1) - 1)) =
          orbit 196 ((k - 1) - 1 + 1) from rfl)
    exact False.elim (canonical_one_sixteen_not_image
      (orbit 196 (k - 1)) K c hc hPorts.1 hPorts.2.1
      (orbit 196 ((k - 1) - 1)) hPreviousStep)
  · have hKH : K + 1 = H := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hWidth
    have hK : 4 ≤ K := by omega
    have hMap : ∀ i, i < K + 1 →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    have hPorts := growing_three_twelve_seventeen_eight_ports
      (columnSum c K) (columnSum a H) K hAd hK hGrow hMap h0 h1 h2 h3
    exact ⟨c, K, hc, hStep, hDigits, hKH, hK, hGrow, hPorts⟩

#print axioms actual_three_twelve_seventeen_eight_incoming

theorem actual_seven_five_fifteen_eighteen_incoming
    (k H : Nat) (a : Nat → Nat) (hk : 4 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (h0 : columnSum a H 0 = 7) (h1 : columnSum a H 1 = 5)
    (h2 : columnSum a H 2 = 15) (h3 : columnSum a H 3 = 18) :
    GenuineSevenFiveFifteenEighteenIncoming k H a := by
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
    · have hs := hTarget.2.2.2.1 0 (by omega)
      have idx : H - 1 - 0 = 3 := by omega
      rw [idx, h0, h3] at hs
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
  · have hKH : K = H := by
      simpa only [nextWidth, hNG, if_true] using hWidth
    have hK : 4 ≤ K := by omega
    have hMap : ∀ i, i < K →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    have hPorts := nongrowing_seven_five_fifteen_eighteen_ports
      (columnSum c K) (columnSum a H) K hAd hK hNG hMap h0 h1 h2 h3
    have hEarlier := actual_three_twelve_seventeen_eight_incoming (k - 1) K c
      (by omega) hc hPorts.1 hPorts.2.1 hPorts.2.2.1 hPorts.2.2.2.1
    exact ⟨c, K, hc, hStep, hDigits, hKH, hK, hNG, hPorts, hEarlier⟩
  · have hKH : K + 1 = H := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hWidth
    have hK : 2 ≤ K := by omega
    have hMap : ∀ i, i < K + 1 →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hColumns i (by omega)
    exact False.elim (growing_seven_five_impossible
      (columnSum c K) (columnSum a H) K hAd hK hGrow hMap h0 h1)

#print axioms actual_seven_five_fifteen_eighteen_incoming

end Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore

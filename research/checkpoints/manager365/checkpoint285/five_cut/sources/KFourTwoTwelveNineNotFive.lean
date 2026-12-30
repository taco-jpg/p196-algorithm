import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFour
import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore

/-!
The full previous index4 result and the whole initial-four exclusion are retained.
For initial A3=5, the same maps force 1<=A4<=6 and betaA4=0 for BOTH P2 branches.
A admissibility is derived from the existing C -> A map using accepted
admissible_next/admissible_congr; no caller width, canonical, or carry input is added.
The Original13 port betaA4=1 is supplied separately by its unchanged retained result.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineNotFive

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineJointFourth
open Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming
open Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore
open Direct196Nongrowth.KFourTwoTwelveNineIndexFour
open Direct196Nongrowth.KFourTwoTwelveNineNotFourCore
open Direct196Nongrowth.KFourTwoTwelveNineNotFour
open Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore

set_option autoImplicit false
set_option Elab.async false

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

private theorem actual_width_five
    (k L : Nat) (d : Nat → Nat) (hk : 6 ≤ k)
    (hd : Canonical (orbit 196 k) d L) : 5 ≤ L := by
  obtain ⟨z, Z, hz, hLower, _hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hLZ : L = Z :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d L hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) z Z hz)
  omega

private theorem initial_four_five_six_transport
    (A C V W : Nat → Nat) (K J N : Nat)
    (hC : OneSixFourIncomingPorts C A K)
    (hV : TenFourteenNineIncomingPorts V C J)
    (hW : FiveSevenFourIncomingPorts W V N) :
    (A 3 = 4 → C 3 = 12 ∧ backCarry C K 4 = 0 ∧
      V 3 = 2 ∧ W 3 = 11 ∧ backCarry W N 4 = 0) ∧
    (A 3 = 5 → C 3 = 12 ∧ backCarry C K 4 = 1 ∧
      V 3 = 2 ∧ W 3 = 11 ∧ backCarry W N 4 = 0) ∧
    (A 3 = 6 → C 3 = 13 ∧ backCarry C K 4 = 0 ∧
      V 3 = 3 ∧ W 3 = 11 ∧ backCarry W N 4 = 1) := by
  rcases hC with
    ⟨c0, c1, c2, cc1, cc2, cc3, bc1, bc2, bc3, cl, bbC, ec, a4, a5, a6, a9⟩
  rcases hV with
    ⟨v0, v1, v2, cv1, cv2, cv3, bv1, bv2, bv3, vu, bbV, ev, c12, c13, c14, c9⟩
  rcases hW with
    ⟨w0, w1, w2, cw1, cw2, cw3, bw1, bw2, bw3, wl, bbW, ew, v2', v3, v4, v9⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := a4 h
    have hv := c12 hc.1
    have hw := v2' hv.1
    exact ⟨hc.1, hc.2.1, hv.1, hw.1, hw.2.1⟩
  · intro h
    have hc := a5 h
    have hv := c12 hc.1
    have hw := v2' hv.1
    exact ⟨hc.1, hc.2.1, hv.1, hw.1, hw.2.1⟩
  · intro h
    have hc := a6 h
    have hv := c13 hc.1
    have hw := v3 hv.1
    exact ⟨hc.1, hc.2.1, hv.1, hw.1, hw.2.1⟩

theorem supplied_two_twelve_nine_five_reflected_zero
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineIndexFour k H a) :
    (GenuineTwoTwelveNineIndexFour k H a ∧ columnSum a H 3 ≠ 4) ∧
      (columnSum a H 3 = 5 →
        1 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6 ∧
          backCarry (columnSum a H) H 4 = 0) := by
  have hPreserved := supplied_two_twelve_nine_not_four k H a hOld
  refine ⟨hPreserved, ?_⟩
  intro hFive
  rcases hOld with
    ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
      hIncoming, hForced, hUpper, hNine, hJoint, hEighteen,
      p, LP, hPSource, hRest⟩
  rcases hRetained with ⟨hc, hStepC, hDigitsC, hKH, hK, hNGC, hPortsC⟩
  rcases hGrowing with ⟨hv, hStepV, hDigitsV, hJK, hJ, hGrowV, hPortsV⟩
  rcases hNongrowing with ⟨hw, hStepW, hDigitsW, hNJ, hN, hNGW, hPortsW⟩
  rcases hPSource with
    ⟨hp, hStepP, hDigitsP, hModesP, hWidthP, hRoomP, hGrowP, hPortsP, hWUpper⟩
  have roomP := actual_width_five ((((k - 1) - 1) - 1) - 1) LP p (by omega) hp
  have roomW : 5 ≤ N := by omega
  have roomV : 5 ≤ J := by omega
  have roomC : 5 ≤ K := by omega
  have roomA : 5 ≤ H := by omega
  have aP := NormalizationBridge.canonical_admissible _ _ _ hp
  have aW := NormalizationBridge.canonical_admissible _ _ _ hw
  have aV := NormalizationBridge.canonical_admissible _ _ _ hv
  have aC := NormalizationBridge.canonical_admissible _ _ _ hc
  have aNextC : Admissible H (nextColumns (columnSum c K) K) := by
    have hn := NormalizationBridge.admissible_next (columnSum c K) K aC
    rw [hDigitsC.width] at hn
    exact hn
  have aA := NormalizationBridge.admissible_congr H
    (nextColumns (columnSum c K) K) (columnSum a H) aNextC hDigitsC.columns
  have mapCA : ∀ i, i < K →
      nextColumns (columnSum c K) K i = columnSum a H i := by
    intro i hi
    exact hDigitsC.columns i (by omega)
  have mapPW : ∀ i, i < LP + 1 →
      nextColumns (columnSum p LP) LP i = columnSum w N i := by
    intro i hi
    exact hDigitsP.columns i (by omega)
  have mapWV : ∀ i, i < N →
      nextColumns (columnSum w N) N i = columnSum v J i := by
    intro i hi
    exact hDigitsW.columns i (by omega)
  have mapVC : ∀ i, i < J + 1 →
      nextColumns (columnSum v J) J i = columnSum c K i := by
    intro i hi
    exact hDigitsV.columns i (by omega)
  have hTransport := initial_four_five_six_transport
    (columnSum a H) (columnSum c K) (columnSum v J) (columnSum w N)
    K J N hPortsC hPortsV hPortsW
  rcases hTransport.2.1 hFive with ⟨hC3, hBC4, hV3, hW3, hBW4⟩
  have hCC3 : carry (columnSum c K) 3 = 0 := hPortsC.2.2.2.2.2.1
  have hCC4 : carry (columnSum c K) 4 = 1 := by
    change (columnSum c K 3 + carry (columnSum c K) 3) / 10 = 1
    rw [hC3, hCC3]
  have hCW3 : carry (columnSum w N) 3 = 0 := hPortsW.2.2.2.2.2.1
  have hCV3 : carry (columnSum v J) 3 = 1 := hPortsV.2.2.2.2.2.1
  have hBV3 : backCarry (columnSum v J) J 3 = 0 :=
    hPortsV.2.2.2.2.2.2.2.2.1
  have hCW4 : carry (columnSum w N) 4 = 1 := by
    change (columnSum w N 3 + carry (columnSum w N) 3) / 10 = 1
    rw [hW3, hCW3]
  have hCV4 : carry (columnSum v J) 4 = 0 := by
    change (columnSum v J 3 + carry (columnSum v J) 3) / 10 = 0
    rw [hV3, hCV3]
  rcases hPortsP with
    ⟨hP0, hCP1, hP1cases, hP2cases, hBP3bound, hBP4bound,
      hBP3eq, hCP4eq, hW3eq, hW3upper, hW9cases, hW11cases, hW12case⟩
  have hPCases :
      (columnSum p LP 3 = 9 ∧ carry (columnSum p LP) 4 = 0 ∧
        backCarry (columnSum p LP) LP 3 = 0 ∧ backCarry (columnSum p LP) LP 4 = 0) ∨
      (columnSum p LP 3 = 18 ∧ carry (columnSum p LP) 4 = 1 ∧
        backCarry (columnSum p LP) LP 3 = 1) := by
    rcases hW11cases hW3 with ⟨hP3, hCP3, hCP4, hBP3, hBP4⟩ | hP18
    · exact Or.inl ⟨hP3, hCP4, hBP3, hBP4⟩
    · exact Or.inr hP18
  have hP4bound : columnSum p LP 4 ≤ 18 := aP.2.2.1 4 (by omega)
  have hBP5bound := backCarry_bounded (columnSum p LP) LP 5 aP.2.2.1
  have hBW5bound := backCarry_bounded (columnSum w N) N 5 aW.2.2.1
  have hBV5bound := backCarry_bounded (columnSum v J) J 5 aV.2.2.1
  have hBC5bound := backCarry_bounded (columnSum c K) K 5 aC.2.2.1
  have hBA5bound := backCarry_bounded (columnSum a H) H 5 aA.2.2.1
  have eBackP := backward (columnSum p LP) LP 4 aP (by omega)
  have eBackW := backward (columnSum w N) N 4 aW (by omega)
  have eBackV := backward (columnSum v J) J 4 aV (by omega)
  have eBackA := backward (columnSum a H) H 4 aA (by omega)
  simp only [Nat.reduceAdd] at eBackP eBackW eBackV eBackA
  have hBackWZero :
      (columnSum w N 4 + backCarry (columnSum w N) N 5) / 10 = 0 := by
    simpa only [hBW4] using eBackW.symm
  have eCP5 : carry (columnSum p LP) 5 =
      (columnSum p LP 4 + carry (columnSum p LP) 4) / 10 := by rfl
  have eCW5 : carry (columnSum w N) 5 = (columnSum w N 4 + 1) / 10 := by
    change (columnSum w N 4 + carry (columnSum w N) 4) / 10 =
      (columnSum w N 4 + 1) / 10
    rw [hCW4]
  have eCV5 : carry (columnSum v J) 5 = columnSum v J 4 / 10 := by
    change (columnSum v J 4 + carry (columnSum v J) 4) / 10 =
      columnSum v J 4 / 10
    rw [hCV4, Nat.add_zero]
  have eCC5 : carry (columnSum c K) 5 = (columnSum c K 4 + 1) / 10 := by
    change (columnSum c K 4 + carry (columnSum c K) 4) / 10 =
      (columnSum c K 4 + 1) / 10
    rw [hCC4]
  have ePW := growing (columnSum p LP) (columnSum w N) LP 4
    aP hGrowP mapPW (by decide) (by omega)
  have eWV := nongrowing (columnSum w N) (columnSum v J) N 4
    aW hNGW mapWV (by omega)
  have eVC := growing (columnSum v J) (columnSum c K) J 4
    aV hGrowV mapVC (by decide) (by omega)
  have eCA := nongrowing (columnSum c K) (columnSum a H) K 4
    aC hNGC mapCA (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at ePW eWV eVC eCA
  have hReduced := growing_eleven_reflected_zero_cases
    (columnSum p LP 3) (columnSum p LP 4) (columnSum w N 4)
    (carry (columnSum p LP) 4) (carry (columnSum p LP) 5)
    (backCarry (columnSum p LP) LP 3) (backCarry (columnSum p LP) LP 4)
    (backCarry (columnSum p LP) LP 5) (backCarry (columnSum w N) N 5)
    hP4bound hBP5bound hBW5bound hPCases eCP5 eBackP hBackWZero ePW
  have eWV' : columnSum v J 4 + 10 * carry (columnSum w N) 5 =
      2 * columnSum w N 4 + 1 + backCarry (columnSum w N) N 5 := by
    simpa only [hCW4, hBW4, Nat.add_zero] using eWV
  have eVC' : columnSum c K 4 + 10 * carry (columnSum v J) 5 =
      columnSum v J 4 + 2 + backCarry (columnSum v J) J 4 := by
    simpa only [hBV3, hV3, hCV4, Nat.add_zero] using eVC
  have eCA' : columnSum a H 4 + 10 * (carry (columnSum c K) 5 + 1) =
      2 * columnSum c K 4 + 1 + backCarry (columnSum c K) K 5 := by
    simpa only [hBC4, hCC4] using eCA
  have hOut := low_two_high_return_restriction
    (columnSum w N 4) (columnSum v J 4) (columnSum c K 4) (columnSum a H 4)
    (carry (columnSum w N) 5) (carry (columnSum v J) 5) (carry (columnSum c K) 5)
    (backCarry (columnSum w N) N 5) (backCarry (columnSum v J) J 4)
    (backCarry (columnSum v J) J 5) (backCarry (columnSum c K) K 5)
    (backCarry (columnSum a H) H 4) (backCarry (columnSum a H) H 5)
    hReduced.2.1 hBW5bound hBV5bound hBC5bound hBA5bound
    hBackWZero eCW5 eWV' eCV5 eBackV eVC' eCC5 eCA' eBackA
  exact ⟨hOut.2.2.1, hOut.2.2.2.1, hOut.2.2.2.2.1⟩

#print axioms supplied_two_twelve_nine_five_reflected_zero

end Direct196Nongrowth.KFourTwoTwelveNineNotFive

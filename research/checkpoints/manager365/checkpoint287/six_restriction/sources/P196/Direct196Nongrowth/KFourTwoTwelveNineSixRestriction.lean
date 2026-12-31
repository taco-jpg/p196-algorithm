import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFive

/-!
SAME initial-six consequences from the complete existing index-four record.
The P2=11 arm has betaA4=0 and therefore selects B3=13,betaB4=1,G3=7,E3=17
when joined to the retained Original13 four-row guard. A betaA4=1 arm instead
forces P2=2 and 10<=W4<=17, W4!=13; the true next-column bits remain correlated.
All original records and the complete no-five result are retained.
No new Original13 wrapper, clock, width, band, admissibility, or history premise.
SOURCE_ONLY_UNCOMPILED; no native or finite-search result.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineSixRestriction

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
open Direct196Nongrowth.KFourTwoTwelveNineNotFive
set_option autoImplicit false
set_option Elab.async false

def GenuineTwoTwelveNineSixRestriction (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
      carry (columnSum c K) K = 0 ∧
      OneSixFourIncomingPorts (columnSum c K) (columnSum a H) K) ∧
    ∃ (v : Nat → Nat) (J : Nat),
      (Canonical (orbit 196 ((k - 1) - 1)) v J ∧
        step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
        SameIncomingDigits v c J K ∧ J + 1 = K ∧ 4 ≤ J ∧
        carry (columnSum v J) J = 1 ∧
        TenFourteenNineIncomingPorts (columnSum v J) (columnSum c K) J) ∧
      ∃ (w : Nat → Nat) (N : Nat),
        (Canonical (orbit 196 (((k - 1) - 1) - 1)) w N ∧
          step (orbit 196 (((k - 1) - 1) - 1)) = orbit 196 ((k - 1) - 1) ∧
          SameIncomingDigits w v N J ∧ N = J ∧ 4 ≤ N ∧
          carry (columnSum w N) N = 0 ∧
          FiveSevenFourIncomingPorts (columnSum w N) (columnSum v J) N) ∧
        100 ≤ ((((k - 1) - 1) - 1) - 1) ∧
        GenuineFiveSevenFourIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourGrowingIncoming (((k - 1) - 1) - 1) N w ∧
        columnSum w N 3 ≤ 12 ∧
        (columnSum v J 3 = 9 →
          columnSum w N 3 = 9 ∧ backCarry (columnSum w N) N 4 = 1 ∧
            carry (columnSum w N) 4 = 0) ∧
        SameFiveSevenFourJointIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourEighteenIncoming (((k - 1) - 1) - 1) N w ∧
  ∃ (p : Nat → Nat) (LP : Nat),
    (Canonical (orbit 196 ((((k - 1) - 1) - 1) - 1)) p LP ∧
    step (orbit 196 ((((k - 1) - 1) - 1) - 1)) = orbit 196 (((k - 1) - 1) - 1) ∧
    SameIncomingDigits p w LP N ∧
    ((LP = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum p LP) (columnSum w N) LP) ∨
      (LP + 1 = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum p LP) (columnSum w N) LP)) ∧
    LP + 1 = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum p LP) (columnSum w N) LP ∧
    columnSum w N 3 ≤ 12) ∧
    ∃ (r : Nat → Nat) (LR : Nat),
      Canonical (orbit 196 (((((k - 1) - 1) - 1) - 1) - 1)) r LR ∧
      step (orbit 196 (((((k - 1) - 1) - 1) - 1) - 1)) = orbit 196 ((((k - 1) - 1) - 1) - 1) ∧
      SameIncomingDigits r p LR LP ∧ LR = LP ∧ 4 ≤ LR ∧
      carry (columnSum r LR) LR = 0 ∧
      SevenFourteenIncomingPorts (columnSum r LR) (columnSum p LP) LR ∧
      JointFourteenFourth (columnSum p LP) (columnSum w N) (columnSum r LR) LP LR ∧
      (columnSum w N 3 = 11 → columnSum p LP 2 = 11 →
        GenuineSevenFiveFifteenEighteenIncoming (((((k - 1) - 1) - 1) - 1) - 1) LR r) ∧
      (columnSum w N 3 = 11 → columnSum p LP 2 = 11 →
        columnSum w N 4 = 9 ∧ carry (columnSum w N) 5 = 1 ∧
          backCarry (columnSum w N) N 4 = backCarry (columnSum w N) N 5 ∧
          GenuineSevenFiveIndexFour (((((k - 1) - 1) - 1) - 1) - 1) LR LP N r p w) ∧
      (columnSum a H 3 = 4 → columnSum p LP 2 = 2) ∧
      (columnSum a H 3 = 5 → columnSum p LP 2 = 11 →
        columnSum v J 4 = 9 ∧
        columnSum c K 4 = 11 + backCarry (columnSum v J) J 4 ∧
        backCarry (columnSum v J) J 4 = backCarry (columnSum v J) J 5 ∧
        columnSum a H 4 =
          3 + 2 * backCarry (columnSum v J) J 4 + backCarry (columnSum c K) K 5 ∧
        3 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6) ∧
      (columnSum a H 3 = 6 → columnSum p LP 2 = 11 →
        columnSum v J 4 = 0 ∧ columnSum c K 4 = 3 ∧
        backCarry (columnSum v J) J 4 = 0 ∧
        columnSum a H 4 = 7 + backCarry (columnSum c K) K 5 ∧
        (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8))
      ∧ (columnSum a H 3 = 6 → columnSum p LP 2 = 11 →
        backCarry (columnSum a H) H 4 = 0)
      ∧ (columnSum a H 3 = 6 →
        9 ≤ columnSum w N 4 ∧ columnSum w N 4 ≤ 17 ∧
        columnSum w N 4 ≠ 13 ∧ carry (columnSum w N) 5 = 1 ∧
        (columnSum v J 4 ≤ 6 ∨ (10 ≤ columnSum v J 4 ∧ columnSum v J 4 ≤ 15)) ∧
        (columnSum w N 4 = 9 →
          backCarry (columnSum w N) N 5 = 1 ∧ columnSum v J 4 = 0 ∧
          columnSum c K 4 = 3 ∧ (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8) ∧
          backCarry (columnSum a H) H 4 = 0) ∧
        (columnSum w N 4 = 14 → backCarry (columnSum w N) N 5 = 1) ∧
        (columnSum w N 4 = 17 → backCarry (columnSum w N) N 5 = 0) ∧
        (backCarry (columnSum a H) H 4 = 1 → columnSum w N 4 ≠ 9))
      ∧ (columnSum a H 3 = 6 → backCarry (columnSum a H) H 4 = 1 →
        columnSum p LP 2 = 2 ∧ 10 ≤ columnSum w N 4 ∧
        columnSum w N 4 ≤ 17 ∧ columnSum w N 4 ≠ 13)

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

private theorem low_seven_eight_reflected_zero
    (x b z : Nat) (hx : x = 7 ∨ x = 8) (hb : b ≤ 1)
    (hz : z = (x + b) / 10) : z = 0 := by
  rcases hx with rfl | rfl <;> omega

private theorem nine_lower_strict
    (x : Nat) (hl : 9 ≤ x) (hn : x ≠ 9) : 10 ≤ x := by
  omega

private theorem six_column_reduction
    (w v c a cw cv cc bw bv bv5 bc ba ba5 : Nat)
    (hw : w ≤ 18) (hbw : bw ≤ 1) (hbv5 : bv5 ≤ 1)
    (hbc : bc ≤ 1) (hba5 : ba5 ≤ 1)
    (eBW : 1 = (w + bw) / 10)
    (eCW : cw = (w + 1) / 10)
    (eWV : v + 10 * (cw + 1) = 2 * w + 1 + bw)
    (eBV : bv = (v + bv5) / 10)
    (eCV : cv = v / 10)
    (eVC : c + 10 * cv = v + 3 + bv)
    (eBC : 0 = (c + bc) / 10)
    (eCC : cc = (c + 1) / 10)
    (eCA : a + 10 * cc = 2 * c + 1 + bc)
    (eBA : ba = (a + ba5) / 10) :
    9 ≤ w ∧ w ≤ 17 ∧ w ≠ 13 ∧ cw = 1 ∧
      (v ≤ 6 ∨ (10 ≤ v ∧ v ≤ 15)) ∧
      (w = 9 → bw = 1 ∧ v = 0 ∧ c = 3 ∧ (a = 7 ∨ a = 8) ∧ ba = 0) ∧
      (w = 14 → bw = 1) ∧ (w = 17 → bw = 0) ∧
      (ba = 1 → w ≠ 9) := by
  have hC : c ≤ 9 := by omega
  have hW : 9 ≤ w := by omega
  have hCW : cw = 1 := by omega
  have hV : v ≤ 18 := by omega
  have hVRange : v ≤ 6 ∨ (10 ≤ v ∧ v ≤ 15) := by
    by_cases h : v < 10
    · left
      omega
    · right
      omega
  have hWUpper : w ≤ 17 := by omega
  have hWNotThirteen : w ≠ 13 := by omega
  have hNine :
      w = 9 → bw = 1 ∧ v = 0 ∧ c = 3 ∧ (a = 7 ∨ a = 8) ∧ ba = 0 := by
    intro h
    have hBW : bw = 1 := by omega
    have hVZero : v = 0 := by omega
    have hBVZero : bv = 0 := by omega
    have hCThree : c = 3 := by omega
    have hALow : a = 7 ∨ a = 8 := by omega
    have hBAZero : ba = 0 := by omega
    exact ⟨hBW, hVZero, hCThree, hALow, hBAZero⟩
  refine ⟨hW, hWUpper, hWNotThirteen, hCW, hVRange, hNine, ?_, ?_, ?_⟩
  · intro h
    omega
  · intro h
    omega
  · intro hBa hNineW
    have hZero := (hNine hNineW).2.2.2.2
    omega

theorem supplied_two_twelve_nine_six_restriction
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineIndexFour k H a) :
    ((GenuineTwoTwelveNineIndexFour k H a ∧ columnSum a H 3 ≠ 4) ∧
      (columnSum a H 3 = 5 →
        1 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6 ∧
          backCarry (columnSum a H) H 4 = 0)) ∧ GenuineTwoTwelveNineSixRestriction k H a := by
  have hParent := supplied_two_twelve_nine_five_reflected_zero k H a hOld
  refine ⟨hParent, ?_⟩
  rcases hOld with
    ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
      hIncoming, hForced, hUpper, hNine, hJoint, hEighteen,
      p, LP, hPSource, r, LR, hr, hStepR, hDigitsR, hLRP, hLR, hNGR,
      hPortsR, hJointR, hEarlierR, hIndexR, hFour, hFive, hSix⟩
  have hc := hRetained.1
  have hDigitsC := hRetained.2.2.1
  have hKH := hRetained.2.2.2.1
  have hClockLe : ((((k - 1) - 1) - 1) - 1) ≤ k - 1 :=
    Nat.le_trans (Nat.sub_le (((k - 1) - 1) - 1) 1)
      (Nat.le_trans (Nat.sub_le ((k - 1) - 1) 1) (Nat.sub_le (k - 1) 1))
  have hAge : 6 ≤ k - 1 :=
    Nat.le_trans (Nat.le_trans (by decide : 6 ≤ 100) hClock) hClockLe
  have roomC := actual_width_five (k - 1) K c hAge hc
  have roomA : 5 ≤ H := by simpa only [hKH] using roomC
  have aC := NormalizationBridge.canonical_admissible _ _ _ hc
  have aNextC : Admissible H (nextColumns (columnSum c K) K) := by
    have hn := NormalizationBridge.admissible_next (columnSum c K) K aC
    rw [hDigitsC.width] at hn
    exact hn
  have aA := NormalizationBridge.admissible_congr H
    (nextColumns (columnSum c K) K) (columnSum a H) aNextC hDigitsC.columns
  have hBit := backCarry_bounded (columnSum a H) H 5 aA.2.2.1
  have hBack := backward (columnSum a H) H 4 aA
    (Nat.lt_of_lt_of_le (by decide : 4 < 5) roomA)
  simp only [Nat.reduceAdd] at hBack
  have hGuard : columnSum a H 3 = 6 → columnSum p LP 2 = 11 →
      backCarry (columnSum a H) H 4 = 0 := by
    intro hA6 hP11
    have hA4 : columnSum a H 4 = 7 ∨ columnSum a H 4 = 8 :=
      (hSix hA6 hP11).2.2.2.2
    exact low_seven_eight_reflected_zero
      (columnSum a H 4) (backCarry (columnSum a H) H 5)
      (backCarry (columnSum a H) H 4) hA4 hBit hBack
  have hColumn : columnSum a H 3 = 6 →
      9 ≤ columnSum w N 4 ∧ columnSum w N 4 ≤ 17 ∧
        columnSum w N 4 ≠ 13 ∧ carry (columnSum w N) 5 = 1 ∧
        (columnSum v J 4 ≤ 6 ∨ (10 ≤ columnSum v J 4 ∧ columnSum v J 4 ≤ 15)) ∧
        (columnSum w N 4 = 9 →
          backCarry (columnSum w N) N 5 = 1 ∧ columnSum v J 4 = 0 ∧
          columnSum c K 4 = 3 ∧ (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8) ∧
          backCarry (columnSum a H) H 4 = 0) ∧
        (columnSum w N 4 = 14 → backCarry (columnSum w N) N 5 = 1) ∧
        (columnSum w N 4 = 17 → backCarry (columnSum w N) N 5 = 0) ∧
        (backCarry (columnSum a H) H 4 = 1 → columnSum w N 4 ≠ 9) := by
    intro hA6
    have hv := hGrowing.1
    have hw := hNongrowing.1
    have hDigitsV := hGrowing.2.2.1
    have hDigitsW := hNongrowing.2.2.1
    have hJK := hGrowing.2.2.2.1
    have hNJ := hNongrowing.2.2.2.1
    have hNGC := hRetained.2.2.2.2.2.1
    have hGrowV := hGrowing.2.2.2.2.2.1
    have hNGW := hNongrowing.2.2.2.2.2.1
    have hPortsC := hRetained.2.2.2.2.2.2
    have hPortsV := hGrowing.2.2.2.2.2.2
    have hPortsW := hNongrowing.2.2.2.2.2.2
    have hAgeW : 6 ≤ (((k - 1) - 1) - 1) :=
      Nat.le_trans (Nat.le_trans (by decide : 6 ≤ 100) hClock)
        (Nat.sub_le (((k - 1) - 1) - 1) 1)
    have roomW := actual_width_five (((k - 1) - 1) - 1) N w hAgeW hw
    have roomV : 5 ≤ J := by simpa only [hNJ] using roomW
    have aW := NormalizationBridge.canonical_admissible _ _ _ hw
    have aV := NormalizationBridge.canonical_admissible _ _ _ hv
    have mapWV : ∀ i, i < N →
        nextColumns (columnSum w N) N i = columnSum v J i := by
      intro i hi
      exact hDigitsW.columns i (by simpa only [hNJ] using hi)
    have mapVC : ∀ i, i < J + 1 →
        nextColumns (columnSum v J) J i = columnSum c K i := by
      intro i hi
      exact hDigitsV.columns i (by simpa only [hJK] using hi)
    have mapCA : ∀ i, i < K →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hDigitsC.columns i (by simpa only [hKH] using hi)
    rcases (initial_four_five_six_transport
      (columnSum a H) (columnSum c K) (columnSum v J) (columnSum w N)
      K J N hPortsC hPortsV hPortsW).2.2 hA6 with
      ⟨hC3, hBC4, hV3, hW3, hBW4⟩
    have hCC3 : carry (columnSum c K) 3 = 0 := hPortsC.2.2.2.2.2.1
    have hCW3 : carry (columnSum w N) 3 = 0 := hPortsW.2.2.2.2.2.1
    have hCV3 : carry (columnSum v J) 3 = 1 := hPortsV.2.2.2.2.2.1
    have hBV3 : backCarry (columnSum v J) J 3 = 0 :=
      hPortsV.2.2.2.2.2.2.2.2.1
    have hCC4 : carry (columnSum c K) 4 = 1 := by
      change (columnSum c K 3 + carry (columnSum c K) 3) / 10 = 1
      rw [hC3, hCC3]
    have hCW4 : carry (columnSum w N) 4 = 1 := by
      change (columnSum w N 3 + carry (columnSum w N) 3) / 10 = 1
      rw [hW3, hCW3]
    have hCV4 : carry (columnSum v J) 4 = 0 := by
      change (columnSum v J 3 + carry (columnSum v J) 3) / 10 = 0
      rw [hV3, hCV3]
    have hiW : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) roomW
    have hiV : 4 < J := Nat.lt_of_lt_of_le (by decide : 4 < 5) roomV
    have hiC : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) roomC
    have hWBound := aW.2.2.1 4 hiW
    have hBW5 := backCarry_bounded (columnSum w N) N 5 aW.2.2.1
    have hBV5 := backCarry_bounded (columnSum v J) J 5 aV.2.2.1
    have hBC5 := backCarry_bounded (columnSum c K) K 5 aC.2.2.1
    have eBackW := backward (columnSum w N) N 4 aW hiW
    have eBackV := backward (columnSum v J) J 4 aV hiV
    have eBackC := backward (columnSum c K) K 4 aC hiC
    simp only [Nat.reduceAdd] at eBackW eBackV eBackC
    have eBW : 1 = (columnSum w N 4 + backCarry (columnSum w N) N 5) / 10 := by
      simpa only [hBW4] using eBackW
    have eBC : 0 = (columnSum c K 4 + backCarry (columnSum c K) K 5) / 10 := by
      simpa only [hBC4] using eBackC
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
    have eWV := nongrowing (columnSum w N) (columnSum v J) N 4 aW hNGW mapWV hiW
    have eVC := growing (columnSum v J) (columnSum c K) J 4
      aV hGrowV mapVC (by decide) hiV
    have eCA := nongrowing (columnSum c K) (columnSum a H) K 4 aC hNGC mapCA hiC
    simp only [Nat.reduceAdd, Nat.reduceSub] at eWV eVC eCA
    have eWV' : columnSum v J 4 + 10 * (carry (columnSum w N) 5 + 1) =
        2 * columnSum w N 4 + 1 + backCarry (columnSum w N) N 5 := by
      simpa only [hCW4, hBW4] using eWV
    have eVC' : columnSum c K 4 + 10 * carry (columnSum v J) 5 =
        columnSum v J 4 + 3 + backCarry (columnSum v J) J 4 := by
      simpa only [hBV3, hV3, hCV4, Nat.add_zero] using eVC
    have eCA' : columnSum a H 4 + 10 * carry (columnSum c K) 5 =
        2 * columnSum c K 4 + 1 + backCarry (columnSum c K) K 5 := by
      simpa only [hBC4, hCC4, Nat.add_zero] using eCA
    exact six_column_reduction
      (columnSum w N 4) (columnSum v J 4) (columnSum c K 4) (columnSum a H 4)
      (carry (columnSum w N) 5) (carry (columnSum v J) 5) (carry (columnSum c K) 5)
      (backCarry (columnSum w N) N 5) (backCarry (columnSum v J) J 4)
      (backCarry (columnSum v J) J 5) (backCarry (columnSum c K) K 5)
      (backCarry (columnSum a H) H 4) (backCarry (columnSum a H) H 5)
      hWBound hBW5 hBV5 hBC5 hBit eBW eCW5 eWV' eBackV eCV5 eVC' eBC eCC5 eCA' hBack
  have hHigh : columnSum a H 3 = 6 → backCarry (columnSum a H) H 4 = 1 →
      columnSum p LP 2 = 2 ∧ 10 ≤ columnSum w N 4 ∧
        columnSum w N 4 ≤ 17 ∧ columnSum w N 4 ≠ 13 := by
    intro hA6 hBA
    have hPortsP := hPSource.2.2.2.2.2.2.2.1
    have hP2 : columnSum p LP 2 = 2 := by
      rcases hPortsP.2.2.2.1 with ⟨hTwo, hCarry, hReflected⟩ |
        ⟨hEleven, hCarry, hReflected⟩
      · exact hTwo
      · exact False.elim (Nat.zero_ne_one ((hGuard hA6 hEleven).symm.trans hBA))
    rcases hColumn hA6 with
      ⟨hLower, hUpper, hNotThirteen, hCarry, hVRange, hNine, hFourteen, hSeventeen, hNotNine⟩
    have hStrict : 10 ≤ columnSum w N 4 :=
      nine_lower_strict (columnSum w N 4) hLower (hNotNine hBA)
    exact ⟨hP2, hStrict, hUpper, hNotThirteen⟩
  exact ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
    hIncoming, hForced, hUpper, hNine, hJoint, hEighteen,
    p, LP, hPSource, r, LR, hr, hStepR, hDigitsR, hLRP, hLR, hNGR,
    hPortsR, hJointR, hEarlierR, hIndexR, hFour, hFive, hSix, hGuard, hColumn, hHigh⟩
theorem initial_six_zero_reflected_row
    (a3 ba4 b3 bb4 g3 e3 : Nat)
    (hSix : a3 = 6) (hZero : ba4 = 0)
    (hRows :
      (a3 = 9 ∧ ba4 = 0 ∧ b3 = 9 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9) ∨
      (a3 = 6 ∧ ba4 = 0 ∧ b3 = 13 ∧ bb4 = 1 ∧ g3 = 7 ∧ e3 = 17) ∨
      (a3 = 6 ∧ ba4 = 1 ∧ b3 = 14 ∧ bb4 = 0 ∧ g3 = 8 ∧ e3 = 18) ∨
      (a3 = 6 ∧ ba4 = 1 ∧ b3 = 14 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9)) :
    b3 = 13 ∧ bb4 = 1 ∧ g3 = 7 ∧ e3 = 17 := by
  rcases hRows with ⟨hA9, hB, hB3, hBB, hG, hE⟩ |
    ⟨hA6, hB, hB3, hBB, hG, hE⟩ |
    ⟨hA6, hB, hB3, hBB, hG, hE⟩ |
    ⟨hA6, hB, hB3, hBB, hG, hE⟩
  · omega
  · exact ⟨hB3, hBB, hG, hE⟩
  · omega
  · omega
#print axioms GenuineTwoTwelveNineSixRestriction
#print axioms supplied_two_twelve_nine_six_restriction
#print axioms initial_six_zero_reflected_row

end Direct196Nongrowth.KFourTwoTwelveNineSixRestriction

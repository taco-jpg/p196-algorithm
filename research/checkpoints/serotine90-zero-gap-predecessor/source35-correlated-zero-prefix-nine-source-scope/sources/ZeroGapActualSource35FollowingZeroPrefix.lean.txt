import P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix
import P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport

/-!
SOURCE_ONLY_NATIVE_PENDING.
The same selected x/y pair keeps its complete zero-prefix parent result.
The physical r boundary gives x(3)=6. The retained first14/first18
alternatives bound the same x(i), so its actual nongrowing successor
y has zeros at every column4<=j<i, without a new branch premise.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction
open P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput
open P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_source35_following_zero_prefix
    (k : Nat) (d : Nat → Nat) (W : Nat)
    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7)
    (h3 : columnSum d W 3 = 9)
    (r : Nat → Nat)
    (hr : Canonical (orbit 196 (k+1)) r W)
    (hr2 : columnSum r W 2 = 15)
    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :
    ∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧
      12 ≤ W ∧ 18 ≤ k ∧
      carry (columnSum p W) W = 0 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p W) 0, carry (columnSum p W) 1,
        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p W) W, carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),
        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p W 4 = 9+e ∧
      carry (columnSum p W) 5 = e ∧
      carry (columnSum p W) (W-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨
       (e = 1 ∧ columnSum d W 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ W ∧ 9 ≤ (k-1) ∧
      Canonical (orbit 196 (k-2)) q W ∧
      Canonical (orbit 196 (k-3)) v V ∧
      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧
      V+1 = W ∧
      nextWidth (columnSum q W) W = W ∧
      nextWidth (columnSum v V) V = W ∧
      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧
      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧
      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,
        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),
        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ W ∧ 11 ≤ (k-1) ∧
      columnSum q W 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q W) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧
        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧
      12 ≤ W ∧ 17 ≤ (k-1) ∧
      carry (columnSum q W) (W-5) = 0 ∧
      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧
      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧
        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧
        (∀ j, 5 ≤ j → j < i →
          NineCorridorColumn (columnSum v V) (columnSum q W)
            (columnSum p W) (columnSum d W) V W j) ∧
        FirstDepartureProfile (columnSum v V) (columnSum q W)
          (columnSum p W) (columnSum d W) V W i ∧
        i+4 < V ∧ 2*i < V ∧
        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)
          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧
        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨
         (columnSum v V i = 18 ∧
           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧
           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧
        (∃ x : Nat → Nat,
          Canonical (orbit 196 (k+2)) x (W+1) ∧
          Admissible (W+1) (columnSum x (W+1)) ∧
          carry (columnSum r W) W = 1 ∧
          nextWidth (columnSum r W) W = W+1 ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧
          columnSum r W 0 = 10 ∧
          carry (columnSum r W) i = 1 ∧
          carry (columnSum r W) (W-i) = 1 ∧
          columnSum r W (i-1) = 9 ∧
          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧
          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧
          (columnSum v V i = 18 →
            columnSum x (W+1) i + 9 = columnSum r W i ∧
            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧
            ((columnSum d W i = 15 ∧
                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨
             (columnSum d W i = 16 ∧
                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨
             (columnSum d W i = 17 ∧
                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧
        (∃ (x y : Nat → Nat),
          Canonical (orbit 196 (k+2)) x (W+1) ∧
          Admissible (W+1) (columnSum x (W+1)) ∧
          Canonical (orbit 196 (k+3)) y (W+1) ∧
          Admissible (W+1) (columnSum y (W+1)) ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧
          columnSum x (W+1) 0 = 1 ∧
          carry (columnSum x (W+1)) (W+1) = 0 ∧
          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum x (W+1)) (W+1) s =
              columnSum y (W+1) s) ∧
          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧
          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧
          (columnSum v V i = 18 →
            carry (columnSum x (W+1)) i = 0 ∧
            carry (columnSum x (W+1)) (i+1) = 0 ∧
            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧
            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧
            columnSum y (W+1) i = 2*columnSum x (W+1) i +
              carry (columnSum x (W+1)) (W-i) ∧
            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧
            ((columnSum d W i = 15 ∧
                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)) ∨
             (columnSum d W i = 16 ∧
                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)) ∨
             (columnSum d W i = 17 ∧
                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)))))
        ∧ (∃ (x y : Nat → Nat),
          Canonical (orbit 196 (k+2)) x (W+1) ∧
          Admissible (W+1) (columnSum x (W+1)) ∧
          Canonical (orbit 196 (k+3)) y (W+1) ∧
          Admissible (W+1) (columnSum y (W+1)) ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧
          columnSum x (W+1) 0 = 1 ∧
          carry (columnSum x (W+1)) (W+1) = 0 ∧
          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum x (W+1)) (W+1) s =
              columnSum y (W+1) s) ∧
          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧
          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧
          (columnSum v V i = 18 →
            carry (columnSum x (W+1)) i = 0 ∧
            carry (columnSum x (W+1)) (i+1) = 0 ∧
            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧
            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧
            columnSum y (W+1) i = 2*columnSum x (W+1) i +
              carry (columnSum x (W+1)) (W-i) ∧
            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧
            ((columnSum d W i = 15 ∧
                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)) ∨
             (columnSum d W i = 16 ∧
                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)) ∨
             (columnSum d W i = 17 ∧
                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)))) ∧
          columnSum x (W+1) 3 = 6 ∧
          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0)) := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined, hNextGrowing, hFollowing⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix
      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3
  have hFollowingCopy := hFollowing
  obtain ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,
    hxy, hXZeros, hX14, hY18⟩ := hFollowingCopy
  have hGrowingCopy := hNextGrowing
  obtain ⟨_xOther, _hxOther, _hxOtherAdm, hrG, _hrWidth, _hrxOther,
    _hRZero, _hRLow, _hRHigh, _hRPrevious, hRNines, _hDeltaBound,
    _hOtherX18⟩ := hGrowingCopy
  have hrAdm :=
    NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr
  have hRLowTwoBound :=
    carry_bounded (columnSum r W) W hrAdm.2.2.1 2 (by omega)
  have hRLowThreeCell :=
    (folded_carry_transition (columnSum r W) W 2 (by omega)
      hrAdm.2.2.2.1).1
  change carry (columnSum r W) 3 =
    (columnSum r W 2+carry (columnSum r W) 2)/10 at hRLowThreeCell
  rw [hr2] at hRLowThreeCell
  have hRLowThree : carry (columnSum r W) 3 = 1 := by omega
  have hRThree : columnSum r W 3 = 9 := hRNines 3 (by omega) (by omega)
  have hDelay := folded_delay_update (columnSum r W) W 2 (by omega)
    hrAdm.2.2.2.1
  have hReflect : W-1-2 = W-3 := by omega
  rw [hr2, hReflect, hrHigh3] at hDelay
  change extended (columnSum r W) W (W-3) = (15+1)%10 at hDelay
  have hDelaySix : extended (columnSum r W) W (W-3) = 6 := by omega
  have hEmission := folded_emission_overflow (columnSum r W) W 3
    (by omega) hrG
  rw [hrx 3 (by omega), hRThree, hRLowThree, hDelaySix] at hEmission
  have hXThree : columnSum x (W+1) 3 = 6 := by omega
  have hAfter : columnSum x (W+1) i ≤ 8 := by
    rcases hCombined with hFourteen | hEighteen
    · have hZero := hX14 hFourteen.1
      omega
    · have hYCopy := hY18 hEighteen.1
      obtain ⟨_, _, _, _, hYValue, _, hYUpper, _⟩ := hYCopy
      have hXSmall : columnSum x (W+1) i ≤ 6 := by omega
      omega
  have hBefore : columnSum x (W+1) (4-1) ≤ 8 := by
    change columnSum x (W+1) 3 ≤ 8
    omega
  have hYZeros :
      ∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0 := by
    have hZeroOutputs := nongrowing_zero_interval_of_small_boundaries
      (columnSum x (W+1)) (W+1) 4 i hxAdm hxNG (by omega) (by omega)
      hBefore hAfter hXZeros
    intro j hj4 hji
    have hZero := hZeroOutputs j hj4 hji
    rw [hxy j (by omega)] at hZero
    exact hZero
  have hFollowingZeros : (∃ (x y : Nat → Nat),
          Canonical (orbit 196 (k+2)) x (W+1) ∧
          Admissible (W+1) (columnSum x (W+1)) ∧
          Canonical (orbit 196 (k+3)) y (W+1) ∧
          Admissible (W+1) (columnSum y (W+1)) ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧
          columnSum x (W+1) 0 = 1 ∧
          carry (columnSum x (W+1)) (W+1) = 0 ∧
          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum x (W+1)) (W+1) s =
              columnSum y (W+1) s) ∧
          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧
          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧
          (columnSum v V i = 18 →
            carry (columnSum x (W+1)) i = 0 ∧
            carry (columnSum x (W+1)) (i+1) = 0 ∧
            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧
            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧
            columnSum y (W+1) i = 2*columnSum x (W+1) i +
              carry (columnSum x (W+1)) (W-i) ∧
            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧
            ((columnSum d W i = 15 ∧
                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)) ∨
             (columnSum d W i = 16 ∧
                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)) ∨
             (columnSum d W i = 17 ∧
                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+
                  carry (columnSum x (W+1)) (W-i)))) ∧
          columnSum x (W+1) 3 = 6 ∧
          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0)) := by
    exact ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,
      hxy, hXZeros, hX14, hY18, hXThree, hYZeros⟩
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined, hNextGrowing, hFollowing, hFollowingZeros⟩

#print axioms actual196_source35_following_zero_prefix

end P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix

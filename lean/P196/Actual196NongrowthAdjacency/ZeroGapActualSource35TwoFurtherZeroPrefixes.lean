import P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix
import P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport

/-!
SOURCE_ONLY_NATIVE_PENDING.
The complete eighty-one-component parent result is retained. The same
selected x/y determines two genuine canonical successors z/u at k+4/k+5.
Small outer columns force y and z to be nongrowing. The existing zero
interval transport gives the successively shorter zero prefixes, with
an explicit empty-interval case and no new caller assumption.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes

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

theorem actual196_source35_two_further_zero_prefixes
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
          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0))
        ∧ (∃ (x y z u : Nat → Nat),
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
          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0) ∧
          columnSum y (W+1) 0 ≤ 3 ∧
          carry (columnSum y (W+1)) (W+1) = 0 ∧
          nextWidth (columnSum y (W+1)) (W+1) = W+1 ∧
          Canonical (orbit 196 (k+4)) z (W+1) ∧
          Admissible (W+1) (columnSum z (W+1)) ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum y (W+1)) (W+1) s =
              columnSum z (W+1) s) ∧
          columnSum z (W+1) 0 ≤ 7 ∧
          carry (columnSum z (W+1)) (W+1) = 0 ∧
          nextWidth (columnSum z (W+1)) (W+1) = W+1 ∧
          (∀ j, 5 ≤ j → j < i-1 → columnSum z (W+1) j = 0) ∧
          Canonical (orbit 196 (k+5)) u (W+1) ∧
          Admissible (W+1) (columnSum u (W+1)) ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum z (W+1)) (W+1) s =
              columnSum u (W+1) s) ∧
          (∀ j, 6 ≤ j → j < i-2 → columnSum u (W+1) j = 0)) := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined, hNextGrowing, hFollowing, hFollowingZeros⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix
      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3
  have hFollowingCopy := hFollowingZeros
  obtain ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,
    hxy, hXZeros, hX14, hY18, hXThree, hYZeros⟩ := hFollowingCopy
  have hXLastBound :=
    carry_bounded (columnSum x (W+1)) (W+1) hxAdm.2.2.1 (W+1-1) (by omega)
  have hXLowZero : carry (columnSum x (W+1)) 0 = 0 := rfl
  have hYOuter := next_column_no_overflow (columnSum x (W+1)) (W+1) 0
    hxAdm.1 hxAdm.2.2.2.1 hxNG
  rw [hxy 0 (by omega), hXOne, hXLowZero] at hYOuter
  simp only [Nat.zero_add, Nat.sub_zero, hxNG] at hYOuter
  have hYHead : columnSum y (W+1) 0 ≤ 3 := by omega
  have hyNG : carry (columnSum y (W+1)) (W+1) = 0 :=
    NormalizationBridge.outer_small_no_overflow
      (columnSum y (W+1)) (W+1) hyAdm (by omega)
  have hYWidth : nextWidth (columnSum y (W+1)) (W+1) = W+1 := by
    simp [nextWidth, hyNG]
  let z : Nat → Nat := output (columnSum y (W+1))
  have hz := canonical_next_no_overflow (orbit 196 (k+3)) y (W+1) hy hyNG
  have hTimeZ : step (orbit 196 (k+3)) = orbit 196 (k+4) := rfl
  rw [hTimeZ] at hz
  change Canonical (orbit 196 (k+4)) z (W+1) at hz
  have hzAdm :=
    NormalizationBridge.canonical_admissible (orbit 196 (k+4)) z (W+1) hz
  have hyz : ∀ s, s < W+1 →
      nextColumns (columnSum y (W+1)) (W+1) s =
        columnSum z (W+1) s := by
    intro s _hs
    simp only [nextColumns, hyNG, ite_true, z]
  have hYLastBound :=
    carry_bounded (columnSum y (W+1)) (W+1) hyAdm.2.2.1 (W+1-1) (by omega)
  have hYLowZero : carry (columnSum y (W+1)) 0 = 0 := rfl
  have hZOuter := next_column_no_overflow (columnSum y (W+1)) (W+1) 0
    hyAdm.1 hyAdm.2.2.2.1 hyNG
  rw [hyz 0 (by omega), hYLowZero] at hZOuter
  simp only [Nat.zero_add, Nat.sub_zero, hyNG] at hZOuter
  have hZHead : columnSum z (W+1) 0 ≤ 7 := by omega
  have hzNG : carry (columnSum z (W+1)) (W+1) = 0 :=
    NormalizationBridge.outer_small_no_overflow
      (columnSum z (W+1)) (W+1) hzAdm (by omega)
  have hZWidth : nextWidth (columnSum z (W+1)) (W+1) = W+1 := by
    simp [nextWidth, hzNG]
  let u : Nat → Nat := output (columnSum z (W+1))
  have hu := canonical_next_no_overflow (orbit 196 (k+4)) z (W+1) hz hzNG
  have hTimeU : step (orbit 196 (k+4)) = orbit 196 (k+5) := rfl
  rw [hTimeU] at hu
  change Canonical (orbit 196 (k+5)) u (W+1) at hu
  have huAdm :=
    NormalizationBridge.canonical_admissible (orbit 196 (k+5)) u (W+1) hu
  have hzu : ∀ s, s < W+1 →
      nextColumns (columnSum z (W+1)) (W+1) s =
        columnSum u (W+1) s := by
    intro s _hs
    simp only [nextColumns, hzNG, ite_true, u]
  have hZZeros : ∀ j, 5 ≤ j → j < i-1 →
      columnSum z (W+1) j = 0 := by
    have hYLeft := hYZeros 4 (by omega) (by omega)
    have hYRight := hYZeros (i-1) (by omega) (by omega)
    have hYBefore : columnSum y (W+1) (5-1) ≤ 8 := by
      change columnSum y (W+1) 4 ≤ 8
      omega
    have hYInner : ∀ j, 5 ≤ j → j < i-1 →
        columnSum y (W+1) j = 0 := by
      intro j hj5 hji
      exact hYZeros j (by omega) (by omega)
    have hZeroOutputs := nongrowing_zero_interval_of_small_boundaries
      (columnSum y (W+1)) (W+1) 5 (i-1) hyAdm hyNG (by omega) (by omega)
      hYBefore (by omega) hYInner
    intro j hj5 hji
    have hZero := hZeroOutputs j hj5 hji
    rw [hyz j (by omega)] at hZero
    exact hZero
  have hUZeros : ∀ j, 6 ≤ j → j < i-2 →
      columnSum u (W+1) j = 0 := by
    by_cases hRoom : 6 < i-2
    · have hZLeft := hZZeros 5 (by omega) (by omega)
      have hZRight := hZZeros (i-2) (by omega) (by omega)
      have hZBefore : columnSum z (W+1) (6-1) ≤ 8 := by
        change columnSum z (W+1) 5 ≤ 8
        omega
      have hZInner : ∀ j, 6 ≤ j → j < i-2 →
          columnSum z (W+1) j = 0 := by
        intro j hj6 hji
        exact hZZeros j (by omega) (by omega)
      have hZeroOutputs := nongrowing_zero_interval_of_small_boundaries
        (columnSum z (W+1)) (W+1) 6 (i-2) hzAdm hzNG (by omega) (by omega)
        hZBefore (by omega) hZInner
      intro j hj6 hji
      have hZero := hZeroOutputs j hj6 hji
      rw [hzu j (by omega)] at hZero
      exact hZero
    · intro j hj6 hji
      omega
  have hFurtherZeros : (∃ (x y z u : Nat → Nat),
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
          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0) ∧
          columnSum y (W+1) 0 ≤ 3 ∧
          carry (columnSum y (W+1)) (W+1) = 0 ∧
          nextWidth (columnSum y (W+1)) (W+1) = W+1 ∧
          Canonical (orbit 196 (k+4)) z (W+1) ∧
          Admissible (W+1) (columnSum z (W+1)) ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum y (W+1)) (W+1) s =
              columnSum z (W+1) s) ∧
          columnSum z (W+1) 0 ≤ 7 ∧
          carry (columnSum z (W+1)) (W+1) = 0 ∧
          nextWidth (columnSum z (W+1)) (W+1) = W+1 ∧
          (∀ j, 5 ≤ j → j < i-1 → columnSum z (W+1) j = 0) ∧
          Canonical (orbit 196 (k+5)) u (W+1) ∧
          Admissible (W+1) (columnSum u (W+1)) ∧
          (∀ s, s < W+1 →
            nextColumns (columnSum z (W+1)) (W+1) s =
              columnSum u (W+1) s) ∧
          (∀ j, 6 ≤ j → j < i-2 → columnSum u (W+1) j = 0)) := by
    exact ⟨x, y, z, u, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,
      hxy, hXZeros, hX14, hY18, hXThree, hYZeros,
      hYHead, hyNG, hYWidth, hz, hzAdm, hyz, hZHead, hzNG, hZWidth,
      hZZeros, hu, huAdm, hzu, hUZeros⟩
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined, hNextGrowing, hFollowing, hFollowingZeros, hFurtherZeros⟩

#print axioms actual196_source35_two_further_zero_prefixes

end P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes

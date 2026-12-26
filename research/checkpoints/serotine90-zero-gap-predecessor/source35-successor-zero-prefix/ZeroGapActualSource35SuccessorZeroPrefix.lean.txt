import P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput
import P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix

/-!
SOURCE_ONLY_NATIVE_PENDING.
The full thirteen callers and seventy-nine parent constructor components
are retained. The same growing successor x has an exact zero prefix.
Its actual nongrowing successor y at k+3 has the correlated first18
column formula with the physical reflected carry left free.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction
open P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix

theorem actual196_source35_successor_zero_prefix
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
                  carry (columnSum x (W+1)) (W-i))))) := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined, hNextGrowing⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output
      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3
  have hNextCopy := hNextGrowing
  obtain ⟨x, hx, hxAdm, hrG, _hRWidth, hrx, hRZero,
    hRLow, hRHigh, _hRPrevious, hRNines, _hDeltaBound, hX18⟩ := hNextCopy
  have hiW : i < W := by omega
  have hrAdm := NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr
  have hZeroOutput := source35_nine_prefix_gives_zero_output
    (columnSum r W) W i hrAdm hrG (by omega) hiW hRNines hRLow hRHigh
  have hXZeros : ∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0 := by
    intro s hs4 hsi
    have hZero := hZeroOutput.1 s hs4 hsi
    rw [hrx s (by omega)] at hZero
    exact hZero
  have hX14 : columnSum v V i = 14 → columnSum x (W+1) i = 0 := by
    intro hV14
    have hRNine : columnSum r W i = 9 := by
      rcases hCombined with hFourteen | hEighteen
      · exact hFourteen.2.2
      · have hV18 := hEighteen.1
        omega
    have hZero := hZeroOutput.2 hRNine
    rw [hrx i (by omega)] at hZero
    exact hZero
  have hExt : extended (columnSum r W) W W = 1 := by
    simp [extended, hrG]
  have hLowZero : carry (columnSum r W) 0 = 0 := rfl
  have hXOuter := folded_emission_overflow (columnSum r W) W 0 (by omega) hrG
  rw [hrx 0 (by omega), hRZero, hLowZero] at hXOuter
  simp only [Nat.sub_zero, hExt] at hXOuter
  have hXOne : columnSum x (W+1) 0 = 1 := by omega
  have hxNG : carry (columnSum x (W+1)) (W+1) = 0 :=
    NormalizationBridge.outer_small_no_overflow
      (columnSum x (W+1)) (W+1) hxAdm (by omega)
  have hXWidth : nextWidth (columnSum x (W+1)) (W+1) = W+1 := by
    simp [nextWidth, hxNG]
  let y : Nat → Nat := output (columnSum x (W+1))
  have hy := canonical_next_no_overflow (orbit 196 (k+2)) x (W+1) hx hxNG
  have hTime : step (orbit 196 (k+2)) = orbit 196 (k+3) := rfl
  rw [hTime] at hy
  change Canonical (orbit 196 (k+3)) y (W+1) at hy
  have hyAdm := NormalizationBridge.canonical_admissible (orbit 196 (k+3)) y (W+1) hy
  have hxy : ∀ s, s < W+1 →
      nextColumns (columnSum x (W+1)) (W+1) s = columnSum y (W+1) s := by
    intro s _hs
    simp only [nextColumns, hxNG, ite_true, y]
  have hY18 : columnSum v V i = 18 →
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
            carry (columnSum x (W+1)) (W-i))) := by
    intro hV18
    obtain ⟨_hXEquation, hXLower, hXUpper, hCorrelations⟩ := hX18 hV18
    have hPreviousZero := hXZeros (i-1) (by omega) (by omega)
    have hNext := small_column_after_zero_next_profile
      (columnSum x (W+1)) (W+1) i hxAdm hxNG (by omega) (by omega)
      hPreviousZero ⟨hXLower, hXUpper⟩
    rw [hxy i (by omega)] at hNext
    obtain ⟨hLow, hLowNext, hHigh, hEpsilon, hValue, hLower, hUpper⟩ := hNext
    have hReflect : (W+1)-(i+1) = W-i := by omega
    rw [hReflect] at hEpsilon hValue
    refine ⟨hLow, hLowNext, hHigh, hEpsilon, hValue, hLower, hUpper, ?_⟩
    rcases hCorrelations with h15 | h16 | h17
    · exact Or.inl ⟨h15.1, by omega⟩
    · exact Or.inr (Or.inl ⟨h16.1, by omega⟩)
    · exact Or.inr (Or.inr ⟨h17.1, by omega⟩)
  have hFollowing : (∃ (x y : Nat → Nat),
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
                  carry (columnSum x (W+1)) (W-i))))) := by
    exact ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,
      hxy, hXZeros, hX14, hY18⟩
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hForwardProfile, hCombined, hNextGrowing, hFollowing⟩

#print axioms actual196_source35_successor_zero_prefix

end P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix

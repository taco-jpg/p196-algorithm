import P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine
import P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine
import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
Retains the supplied actual5279 representation, its complete exact-nine
predecessor, and every fact of that SAME predecessor's actual21134 history.
The finite first departure uses the existing widths and actual carry ports.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_five_two_seven_nine_first_departure
    (k : Nat) (d : Nat → Nat) (W : Nat)
    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7)
    (h3 : columnSum d W 3 = 9) :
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
        i+4 < V ∧ 2*i < V := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd,
    hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases,
    heZero, hfOne, hdNine⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine
      k d W hd hW h0 h1 h2 h3
  obtain ⟨hp0, hpHead1⟩ := List.cons.inj hpHead
  obtain ⟨hp1, hpHead2⟩ := List.cons.inj hpHead1
  obtain ⟨hp2, hpHead3⟩ := List.cons.inj hpHead2
  have hp3 : columnSum p W 3 = 4 := (List.cons.inj hpHead3).1
  have hpHigh4 : carry (columnSum p W) (W-4) = 1 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj hpHigh).2).2).2).2).1
  obtain ⟨q, v, V, a, b, c, h, hW8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqp, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11,
    hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5,
    hqLow5, hFifthTarget, hW12Again, hk17,
    hQHigh5Zero, hpExactNine, hpLow5Zero⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine
      (k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hpHigh4
  have hClockCopy := hclock
  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩
  have hpHigh5One : carry (columnSum p W) (W-5) = 1 :=
    hpHigh5.trans hfOne
  obtain ⟨i, hi5, hiV, hiNine, hState, hEarlier, hProfile⟩ :=
    growing_nine_corridor_first_departure
      (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) V W
      hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd
      (by omega) hv4 hvLow5 hvHigh5 hqLow5 hQHigh5Zero hpLow5Zero hpHigh5One
  have hiRoom : i+4 < V := by
    have hNearIndex : V-4 < V := by omega
    have hMirrorIndex : V-1-(V-4) = 3 := by omega
    have hNear : columnSum v V (V-4) = 4 := by
      have hSym := hvAdm.2.2.2.1 (V-4) hNearIndex
      rw [hMirrorIndex, hv3] at hSym
      exact hSym
    by_cases hEarly : i < V-4
    · omega
    · by_cases hStrict : V-4 < i
      · have hNine : columnSum v V (V-4) = 9 :=
          (hEarlier (V-4) (by omega) hStrict).1
        omega
      · have hEq : V-4 = i := by omega
        rw [hEq] at hNear
        have hFourteen : 14 ≤ columnSum v V i := hProfile.1
        omega
  have hiBeforeMiddle : 2*i < V := by
    have hLow : carry (columnSum v V) i = 0 := hState.2.1
    have hHigh : carry (columnSum v V) (V-i) = 1 := hState.2.2.1
    by_cases hEarly : 2*i < V
    · exact hEarly
    · by_cases hEq : V-i = i
      · rw [hEq] at hHigh
        omega
      · have hReflectedFirst : 5 ≤ V-i := by omega
        have hReflectedEarlier : V-i < i := by omega
        have hReflectedState :
            NineCorridorState (columnSum v V) (columnSum q W)
              (columnSum p W) V W (V-i) :=
          (hEarlier (V-i) hReflectedFirst hReflectedEarlier).2.2.2.2.1
        have hReflectedZero : carry (columnSum v V) (V-i) = 0 :=
          hReflectedState.2.1
        omega
  have hQTime : (k-1)-1 = k-2 := by omega
  have hVTime : (k-1)-2 = k-3 := by omega
  have hqcanActual : Canonical (orbit 196 (k-2)) q W := by
    simpa only [hQTime] using hqcan
  have hvcanActual : Canonical (orbit 196 (k-3)) v V := by
    simpa only [hVTime] using hvcan
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd,
    hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases,
    heZero, hfOne, hdNine,
    q, v, V, a, b, c, h, hW8, hk9,
    hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ,
    hqp, hvq, hclock, hqHead, hqLow, hqHigh,
    ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11,
    hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5,
    hqLow5, hFifthTarget, hW12Again, hk17,
    hQHigh5Zero, hpExactNine, hpLow5Zero,
    i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle⟩

#print axioms actual196_five_two_seven_nine_first_departure

end P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture

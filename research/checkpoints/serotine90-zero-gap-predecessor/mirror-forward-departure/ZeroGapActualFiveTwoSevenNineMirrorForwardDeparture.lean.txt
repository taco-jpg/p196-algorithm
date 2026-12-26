import P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture
import P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
Retains the entire SAME mirror parent:67 facts and78 constructor components.
The original nine caller arguments are unchanged. The four explicit SAME
forward-row inputs match the reviewed Source35 forward wrapper exactly.
Only the parent's silent14/target-nine/oldest-nine branch is refined.
The selected mirror witness and all preceding physical carries stay fixed.
No extra caller age, target-nine, mirror-existence or endpoint premise is added.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_five_two_seven_nine_mirror_forward_departure
    (k : Nat) (d : Nat → Nat) (W : Nat)
    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7)
    (h3 : columnSum d W 3 = 9)
    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)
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
        (columnSum v V i = 14 → columnSum d W i = 9 →
          columnSum d W (i+1) = 9 →
          FourteenSilentNextProfile (columnSum v V) (columnSum q W)
            (columnSum p W) V W i) ∧
        (columnSum v V i = 14 → columnSum d W i = 9 →
          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →
          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧
            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧
            (∀ r, i+2 ≤ r → r < j →
              MirrorNineColumn (columnSum v V) (columnSum q W)
                (columnSum p W) (columnSum d W) V W r) ∧
            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)
              (columnSum p W) (columnSum d W) V W j) ∧
        (columnSum v V i = 14 → columnSum d W i = 9 →
          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →
          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧
            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧
            (∀ s, i+2 ≤ s → s < j →
              MirrorNineColumn (columnSum v V) (columnSum q W)
                (columnSum p W) (columnSum d W) V W s) ∧
            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)
              (columnSum p W) (columnSum d W) V W j ∧
            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)
              (columnSum p W) (columnSum d W) (columnSum r W) V W j) := by
  obtain ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hNext, hMirrorExit⟩ :=
    P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure
      k d W hd hW h0 h1 h2 h3
  have hdAdm := NormalizationBridge.canonical_admissible (orbit 196 k) d W hd
  have hrAdm := NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr
  have hdNG : carry (columnSum d W) W = 0 :=
    NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)
  have hNextCan := canonical_next_no_overflow (orbit 196 k) d W hd hdNG
  have hTime : step (orbit 196 k) = orbit 196 (k+1) := rfl
  rw [hTime] at hNextCan
  have hOutputEq : ∀ j, j < W → output (columnSum d W) j = r j :=
    value_injective (output (columnSum d W)) r W
      (fun j _ => output_bounded _ j) hr.2.1
      (hNextCan.2.2.2.trans hr.2.2.2.symm)
  have hdr : ∀ j, j < W →
      nextColumns (columnSum d W) W j = columnSum r W j := by
    intro j hj
    have hMirror : W-1-j < W := by omega
    simp only [nextColumns, hdNG, ite_true, columnSum, reflected]
    rw [hOutputEq j hj, hOutputEq (W-1-j) hMirror]
  have hdLow2 : carry (columnSum d W) 2 = 0 := by
    simp [carry, h0, h1]
  have hdLow3 : carry (columnSum d W) 3 = 0 := by
    simp [carry, h0, h1, h2]
  have hReflect2 : W-1-2 = W-3 := by omega
  have hHigh3Bound := carry_bounded (columnSum d W) W hdAdm.2.2.1
    (W-3) (Nat.sub_le W 3)
  have hForward2 := next_column_no_overflow (columnSum d W) W 2
    (by omega) hdAdm.2.2.2.1 hdNG
  rw [hdr 2 (by omega), hr2, hdLow3, h2, hdLow2, hReflect2] at hForward2
  have hdHigh3 : carry (columnSum d W) (W-3) = 1 := by omega
  have hNines : ∀ j, 3 ≤ j → j < i → columnSum d W j = 9 := by
    intro j hj3 hji
    by_cases hThree : j = 3
    · simpa only [hThree] using h3
    · by_cases hFour : j = 4
      · simpa only [hFour] using hdNine
      · exact (hEarlier j (by omega) hji).2.2.2.1
  have hForwardMirror :
      columnSum v V i = 14 → columnSum d W i = 9 →
      columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →
      ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧
        MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧
        (∀ s, i+2 ≤ s → s < j →
          MirrorNineColumn (columnSum v V) (columnSum q W)
            (columnSum p W) (columnSum d W) V W s) ∧
        MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)
          (columnSum p W) (columnSum d W) V W j ∧
        MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)
          (columnSum p W) (columnSum d W) (columnSum r W) V W j := by
    intro hFourteen hNine hNextNine hOldestNine
    obtain ⟨j, hjStart, hjV, hjNotNine, hjState, hjPrefix, hjProfile⟩ :=
      hMirrorExit hFourteen hNine hNextNine hOldestNine
    have hForward :=
      mirror_first_departure_forward_restriction
        (columnSum v V) (columnSum q W) (columnSum p W)
        (columnSum d W) (columnSum r W) V W i j
        hdAdm hrAdm hdNG hdr hVQ (by omega) hNines hNine hNextNine
        hjStart hjPrefix hjProfile hdLow3 hdHigh3 hrHigh3
    exact ⟨j, hjStart, hjV, hjNotNine, hjState, hjPrefix, hjProfile, hForward⟩
  exact ⟨p, e, f, hp, hpa, hW12, hk18, hpNG, hpWidth, hpd, hpHead, hpLow, hpHigh, he, hf, hp4, hpLow5, hpHigh5, hOldCases, heZero, hfOne, hdNine, q, v, V, a, b, c, h, hW8, hk9, hqcanActual, hvcanActual, hqAdm, hvAdm, hVQ, hQL, hvQ, hqp, hvq, hclock, hqHead, hqLow, hqHigh, ha, hb, hc, hh, hvHead, hvLow, hvHigh, hW9, hk11, hq4, hv3, hv4, hvLow4, hvLow5, hvHigh4, hvHigh5, hqLow5, hFifthTarget, hW12Again, hk17, hQHigh5Zero, hpExactNine, hpLow5Zero, i, hi5, hiV, hiNine, hState, hEarlier, hProfile, hiRoom, hiBeforeMiddle, hNext, hMirrorExit, hForwardMirror⟩

#print axioms actual196_five_two_seven_nine_mirror_forward_departure

end P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture

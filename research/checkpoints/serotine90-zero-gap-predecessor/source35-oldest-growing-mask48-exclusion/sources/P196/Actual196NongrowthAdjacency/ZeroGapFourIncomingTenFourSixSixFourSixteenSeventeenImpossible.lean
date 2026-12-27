import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
import P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming

/-!
SOURCE_ONLY_UNCOMPILED.
Four finite incoming edges exclude the exact paired prefix
[10,4,6,6,4,16,17]. The existing five-leading triple classifier and
two-edge2/11 clock theorem are reused on the SAME rows.
The terminal physical growing-output bound is stated separately.
No graph enumeration, global occurrence, or original196 conclusion
is assumed. The target width8 guard derives source room7 even if
the first edge grows; actual original18 supplies width at least22.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem growing_next_emission
    (v : Nat → Nat) (V i : Nat)
    (hv : Admissible V v) (hi : i+1 < V)
    (hg : carry v V = 1) :
    nextColumns v V (i+1) =
      (v (i+1) + carry v (i+1)) % 10 +
        (v i + carry v (V-(i+1))) % 10 := by
  have hd := folded_delay_update v V i (by omega) hv.2.2.2.1
  have hIndex : V-1-i = V-(i+1) := by omega
  rw [hIndex] at hd
  have he := folded_emission_overflow v V (i+1) hi hg
  rw [hd] at he
  exact he

private theorem growing_ten_four_six_six_four_sixteen_seventh_le_sixteen
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 7 ≤ V)
    (hG : carry v V = 1)
    (h0 : nextColumns v V 0 = 10)
    (h1 : nextColumns v V 1 = 4)
    (h2 : nextColumns v V 2 = 6)
    (h3 : nextColumns v V 3 = 6)
    (h4 : nextColumns v V 4 = 4)
    (h5 : nextColumns v V 5 = 16) :
    nextColumns v V 6 ≤ 16 := by
  have hL0 : carry v 0 = 0 := rfl
  have b0 := hv.2.2.1 0 (by omega)
  have b1 := hv.2.2.1 1 (by omega)
  have b2 := hv.2.2.1 2 (by omega)
  have b3 := hv.2.2.1 3 (by omega)
  have b4 := hv.2.2.1 4 (by omega)
  have b5 := hv.2.2.1 5 (by omega)
  have bL1 := carry_bounded v V hv.2.2.1 1 (by omega)
  have bH1 := carry_bounded v V hv.2.2.1 (V-1) (Nat.sub_le V 1)
  have bL2 := carry_bounded v V hv.2.2.1 2 (by omega)
  have bH2 := carry_bounded v V hv.2.2.1 (V-2) (Nat.sub_le V 2)
  have bL3 := carry_bounded v V hv.2.2.1 3 (by omega)
  have bH3 := carry_bounded v V hv.2.2.1 (V-3) (Nat.sub_le V 3)
  have bL4 := carry_bounded v V hv.2.2.1 4 (by omega)
  have bH4 := carry_bounded v V hv.2.2.1 (V-4) (Nat.sub_le V 4)
  have bL5 := carry_bounded v V hv.2.2.1 5 (by omega)
  have bH5 := carry_bounded v V hv.2.2.1 (V-5) (Nat.sub_le V 5)
  have bL6 := carry_bounded v V hv.2.2.1 6 (by omega)
  have bH6 := carry_bounded v V hv.2.2.1 (V-6) (Nat.sub_le V 6)
  obtain ⟨hLow1, hHigh0⟩ := folded_carry_transition v V 0 hv.1 hv.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hL0, Nat.add_zero] at hLow1 hHigh0
  have hOuter := next_column_overflow_outer v V hv.1 hG
  rw [h0] at hOuter
  have hv0 : v 0 = 9 := by omega
  have hL1 : carry v 1 = 0 := by omega
  have hH1 : carry v (V-1) = 1 := by omega
  have hIndex1 : V-1-1 = V-2 := by omega
  obtain ⟨hLow2, hHigh1⟩ :=
    folded_carry_transition v V 1 (by omega) hv.2.2.2.1
  change carry v 2 = (v 1 + carry v 1) / 10 at hLow2
  rw [hIndex1] at hHigh1
  have hEmit1 := growing_next_emission v V 0 hv (by omega) hG
  change nextColumns v V 1 =
    (v 1 + carry v 1) % 10 +
      (v 0 + carry v (V-1)) % 10 at hEmit1
  rw [h1] at hEmit1
  have hCell1 : v 1 = 14 ∧ carry v 2 = 1 := by omega
  obtain ⟨hv1,hL2⟩ := hCell1
  have hIndex2 : V-1-2 = V-3 := by omega
  obtain ⟨hLow3, hHigh2⟩ :=
    folded_carry_transition v V 2 (by omega) hv.2.2.2.1
  change carry v 3 = (v 2 + carry v 2) / 10 at hLow3
  rw [hIndex2] at hHigh2
  have hEmit2 := growing_next_emission v V 1 hv (by omega) hG
  change nextColumns v V 2 =
    (v 2 + carry v 2) % 10 +
      (v 1 + carry v (V-2)) % 10 at hEmit2
  rw [h2] at hEmit2
  have hCell2 : v 2 = 1+9*carry v (V-2) ∧
      carry v 3 = carry v (V-2) := by omega
  obtain ⟨hv2,hL3⟩ := hCell2
  have hIndex3 : V-1-3 = V-4 := by omega
  obtain ⟨hLow4, hHigh3⟩ :=
    folded_carry_transition v V 3 (by omega) hv.2.2.2.1
  change carry v 4 = (v 3 + carry v 3) / 10 at hLow4
  rw [hIndex3] at hHigh3
  have hEmit3 := growing_next_emission v V 2 hv (by omega) hG
  change nextColumns v V 3 =
    (v 3 + carry v 3) % 10 +
      (v 2 + carry v (V-3)) % 10 at hEmit3
  rw [h3] at hEmit3
  have hCell3 : v 3 = 5+9*carry v (V-3) ∧
      carry v 4 = carry v (V-3) := by omega
  obtain ⟨hv3,hL4⟩ := hCell3
  have hIndex4 : V-1-4 = V-5 := by omega
  obtain ⟨hLow5, hHigh4⟩ :=
    folded_carry_transition v V 4 (by omega) hv.2.2.2.1
  change carry v 5 = (v 4 + carry v 4) / 10 at hLow5
  rw [hIndex4] at hHigh4
  have hEmit4 := growing_next_emission v V 3 hv (by omega) hG
  change nextColumns v V 4 =
    (v 4 + carry v 4) % 10 +
      (v 3 + carry v (V-4)) % 10 at hEmit4
  rw [h4] at hEmit4
  have hCell4 : v 4 = 9 ∧ carry v 5 = 1 ∧
      carry v (V-4) = 0 ∧ carry v (V-5) = 0 := by omega
  obtain ⟨hv4,hL5,hH4,hH5⟩ := hCell4
  have hIndex5 : V-1-5 = V-6 := by omega
  obtain ⟨hLow6, hHigh5⟩ :=
    folded_carry_transition v V 5 (by omega) hv.2.2.2.1
  change carry v 6 = (v 5 + carry v 5) / 10 at hLow6
  rw [hIndex5] at hHigh5
  have hEmit5 := growing_next_emission v V 4 hv (by omega) hG
  change nextColumns v V 5 =
    (v 5 + carry v 5) % 10 +
      (v 4 + carry v (V-5)) % 10 at hEmit5
  rw [h5] at hEmit5
  have hCell5 : v 5 = 6 ∧ carry v 6 = 0 := by omega
  obtain ⟨hv5,hL6⟩ := hCell5
  have hDelay : (v 5 + carry v (V-6)) % 10 ≤ 7 := by omega
  have hUnit : (v 6 + carry v 6) % 10 ≤ 9 := by omega
  have hEmit6 := growing_next_emission v V 5 hv (by omega) hG
  change nextColumns v V 6 =
    (v 6 + carry v 6) % 10 +
      (v 5 + carry v (V-6)) % 10 at hEmit6
  omega

theorem one_five_ten_ten_five_one_seventh_le_ten
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 7 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 10)
    (h3 : nextColumns v V 3 = 10)
    (h4 : nextColumns v V 4 = 5)
    (h5 : nextColumns v V 5 = 1) :
    nextColumns v V 6 ≤ 10 := by
  have hPositive := hv.2.1
  have hL0 : carry v 0 = 0 := rfl
  have b0 := hv.2.2.1 0 (by omega)
  have b1 := hv.2.2.1 1 (by omega)
  have b2 := hv.2.2.1 2 (by omega)
  have b3 := hv.2.2.1 3 (by omega)
  have b4 := hv.2.2.1 4 (by omega)
  have b5 := hv.2.2.1 5 (by omega)
  have bL1 := carry_bounded v V hv.2.2.1 1 (by omega)
  have bH1 := carry_bounded v V hv.2.2.1 (V-1) (Nat.sub_le V 1)
  have bL2 := carry_bounded v V hv.2.2.1 2 (by omega)
  have bH2 := carry_bounded v V hv.2.2.1 (V-2) (Nat.sub_le V 2)
  have bL3 := carry_bounded v V hv.2.2.1 3 (by omega)
  have bH3 := carry_bounded v V hv.2.2.1 (V-3) (Nat.sub_le V 3)
  have bL4 := carry_bounded v V hv.2.2.1 4 (by omega)
  have bH4 := carry_bounded v V hv.2.2.1 (V-4) (Nat.sub_le V 4)
  have bL5 := carry_bounded v V hv.2.2.1 5 (by omega)
  have bH5 := carry_bounded v V hv.2.2.1 (V-5) (Nat.sub_le V 5)
  have bL6 := carry_bounded v V hv.2.2.1 6 (by omega)
  have bH6 := carry_bounded v V hv.2.2.1 (V-6) (Nat.sub_le V 6)
  obtain ⟨hLow1, hHigh0⟩ := folded_carry_transition v V 0 hv.1 hv.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hL0, Nat.add_zero] at hLow1 hHigh0
  have hG : carry v V = 1 := by
    have bG := carry_bounded v V hv.2.2.1 V (Nat.le_refl V)
    by_cases hNG : carry v V = 0
    · have hEmit0 := next_column_no_overflow v V 0 hv.1 hv.2.2.2.1 hNG
      rw [h0] at hEmit0
      simp only [Nat.zero_add, Nat.sub_zero, hL0, Nat.add_zero] at hEmit0
      omega
    · omega
  have hOuter := next_column_overflow_outer v V hv.1 hG
  rw [h0] at hOuter
  have hv0 : v 0 = 10 := by omega
  have hL1 : carry v 1 = 1 := by omega
  have hIndex1 : V-1-1 = V-2 := by omega
  obtain ⟨hLow2, hHigh1⟩ :=
    folded_carry_transition v V 1 (by omega) hv.2.2.2.1
  change carry v 2 = (v 1 + carry v 1) / 10 at hLow2
  rw [hIndex1] at hHigh1
  have hEmit1 := growing_next_emission v V 0 hv (by omega) hG
  change nextColumns v V 1 =
    (v 1 + carry v 1) % 10 +
      (v 0 + carry v (V-1)) % 10 at hEmit1
  rw [h1] at hEmit1
  have hCell1 : v 1 = 4+9*carry v 2 ∧
      carry v (V-1) = carry v 2 := by omega
  obtain ⟨hv1,hH1⟩ := hCell1
  have hIndex2 : V-1-2 = V-3 := by omega
  obtain ⟨hLow3, hHigh2⟩ :=
    folded_carry_transition v V 2 (by omega) hv.2.2.2.1
  change carry v 3 = (v 2 + carry v 2) / 10 at hLow3
  rw [hIndex2] at hHigh2
  have hEmit2 := growing_next_emission v V 1 hv (by omega) hG
  change nextColumns v V 2 =
    (v 2 + carry v 2) % 10 +
      (v 1 + carry v (V-2)) % 10 at hEmit2
  rw [h2] at hEmit2
  have hCell2 : v 2 = 6+9*carry v 3 ∧
      carry v (V-2) = carry v 3 := by omega
  obtain ⟨hv2,hH2⟩ := hCell2
  have hIndex3 : V-1-3 = V-4 := by omega
  obtain ⟨hLow4, hHigh3⟩ :=
    folded_carry_transition v V 3 (by omega) hv.2.2.2.1
  change carry v 4 = (v 3 + carry v 3) / 10 at hLow4
  rw [hIndex3] at hHigh3
  have hEmit3 := growing_next_emission v V 2 hv (by omega) hG
  change nextColumns v V 3 =
    (v 3 + carry v 3) % 10 +
      (v 2 + carry v (V-3)) % 10 at hEmit3
  rw [h3] at hEmit3
  have hCell3 : v 3 = 4+9*carry v 4 ∧
      carry v (V-3) = carry v 4 := by omega
  obtain ⟨hv3,hH3⟩ := hCell3
  have hIndex4 : V-1-4 = V-5 := by omega
  obtain ⟨hLow5, hHigh4⟩ :=
    folded_carry_transition v V 4 (by omega) hv.2.2.2.1
  change carry v 5 = (v 4 + carry v 4) / 10 at hLow5
  rw [hIndex4] at hHigh4
  have hEmit4 := growing_next_emission v V 3 hv (by omega) hG
  change nextColumns v V 4 =
    (v 4 + carry v 4) % 10 +
      (v 3 + carry v (V-4)) % 10 at hEmit4
  rw [h4] at hEmit4
  have hCell4 : v 4 = 1+9*carry v 5 ∧
      carry v (V-4) = carry v 5 := by omega
  obtain ⟨hv4,hH4⟩ := hCell4
  have hIndex5 : V-1-5 = V-6 := by omega
  obtain ⟨hLow6, hHigh5⟩ :=
    folded_carry_transition v V 5 (by omega) hv.2.2.2.1
  change carry v 6 = (v 5 + carry v 5) / 10 at hLow6
  rw [hIndex5] at hHigh5
  have hEmit5 := growing_next_emission v V 4 hv (by omega) hG
  change nextColumns v V 5 =
    (v 5 + carry v 5) % 10 +
      (v 4 + carry v (V-5)) % 10 at hEmit5
  rw [h5] at hEmit5
  have hCell5 : v 5 = 9*carry v 6 ∧
      carry v (V-5) = carry v 6 ∧
      (carry v 6 = 1 → carry v (V-6) = 1) := by omega
  obtain ⟨hv5,hH5,hBack⟩ := hCell5
  have hDelay : (v 5 + carry v (V-6)) % 10 ≤ 1 := by
    by_cases hz : carry v 6 = 0
    · omega
    · have ho : carry v 6 = 1 := by omega
      have hh := hBack ho
      omega
  have hUnit : (v 6 + carry v 6) % 10 ≤ 9 := by omega
  have hEmit6 := growing_next_emission v V 5 hv (by omega) hG
  change nextColumns v V 6 =
    (v 6 + carry v 6) % 10 +
      (v 5 + carry v (V-6)) % 10 at hEmit6
  omega

private theorem same_nongrowing_cell_balance
    (u : Nat → Nat) (U i : Nat) (hu : Admissible U u)
    (hi : i < U) (hNG : carry u U = 0) :
    carry u (i+1) = (u i + carry u i) / 10 ∧
    carry u (U-i) = (u i + carry u (U-(i+1))) / 10 ∧
    nextColumns u U i + 10 * (carry u (i+1) + carry u (U-i)) =
      2 * u i + carry u i + carry u (U-(i+1)) := by
  have hIndex : U-1-i = U-(i+1) := by omega
  obtain ⟨hLow, hHigh⟩ :=
    folded_carry_transition u U i hi hu.2.2.2.1
  have hEmit := next_column_no_overflow u U i hi hu.2.2.2.1 hNG
  rw [hIndex] at hHigh hEmit
  exact ⟨hLow, hHigh, hEmit⟩

private theorem mask48_first_incoming_profile
    (q t : Nat → Nat) (Q T : Nat)
    (hq : Admissible Q q)
    (hWidth : nextWidth q Q = T)
    (hEdge : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 8 ≤ T)
    (hHead : [t 0,t 1,t 2,t 3,t 4,t 5,t 6] = [10,4,6,6,4,16,17]) :
    Q = T ∧ carry q Q = 0 ∧
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [5,2,3,3,2,8,8] := by
  have h0 : t 0 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hHead
  have h1 : t 1 = 4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hHead
  have h2 : t 2 = 6 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hHead
  have h3 : t 3 = 6 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hHead
  have h4 : t 4 = 4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hHead
  have h5 : t 5 = 16 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hHead
  have h6 : t 6 = 17 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hHead
  have hOut0 : nextColumns q Q 0 = 10 :=
    (hEdge 0 (by omega)).trans h0
  have hOut1 : nextColumns q Q 1 = 4 :=
    (hEdge 1 (by omega)).trans h1
  have hOut2 : nextColumns q Q 2 = 6 :=
    (hEdge 2 (by omega)).trans h2
  have hOut3 : nextColumns q Q 3 = 6 :=
    (hEdge 3 (by omega)).trans h3
  have hOut4 : nextColumns q Q 4 = 4 :=
    (hEdge 4 (by omega)).trans h4
  have hOut5 : nextColumns q Q 5 = 16 :=
    (hEdge 5 (by omega)).trans h5
  have hOut6 : nextColumns q Q 6 = 17 :=
    (hEdge 6 (by omega)).trans h6
  have hQSeven : 7 ≤ Q := by
    have hBound : nextWidth q Q ≤ Q+1 := by
      unfold nextWidth
      split <;> omega
    omega
  have hNG : carry q Q = 0 := by
    by_cases hz : carry q Q = 0
    · exact hz
    · have hb := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)
      have hg : carry q Q = 1 := by omega
      have hBound :=
        growing_ten_four_six_six_four_sixteen_seventh_le_sixteen
          q Q hq hQSeven hg hOut0 hOut1 hOut2 hOut3 hOut4 hOut5
      omega
  have hQT : Q = T := by simpa only [nextWidth,hNG,if_true] using hWidth
  have hL0 : carry q 0 = 0 := rfl
  have b0 := hq.2.2.1 0 (by omega)
  have bL1 := carry_bounded q Q hq.2.2.1 1 (by omega)
  have bH1 := carry_bounded q Q hq.2.2.1 (Q-1) (Nat.sub_le Q 1)
  obtain ⟨hLow1,hHigh0,hEmit0⟩ :=
    same_nongrowing_cell_balance q Q 0 hq (by omega) hNG
  change carry q 1 = (q 0 + carry q 0) / 10 at hLow1
  change carry q Q = (q 0 + carry q (Q-1)) / 10 at hHigh0
  change nextColumns q Q 0 + 10 * (carry q 1 + carry q Q) =
    2 * q 0 + carry q 0 + carry q (Q-1) at hEmit0
  rw [hL0] at hLow1 hEmit0
  rw [hNG] at hHigh0 hEmit0
  rw [hOut0] at hEmit0
  have hCell0 : q 0 = 5 ∧ carry q 1 = 0 ∧
      carry q (Q-1) = 0 := by omega
  obtain ⟨hq0,hL1,hH1⟩ := hCell0
  have b1 := hq.2.2.1 1 (by omega)
  have bL2 := carry_bounded q Q hq.2.2.1 2 (by omega)
  have bH2 := carry_bounded q Q hq.2.2.1 (Q-2) (Nat.sub_le Q 2)
  obtain ⟨hLow2,hHigh1,hEmit1⟩ :=
    same_nongrowing_cell_balance q Q 1 hq (by omega) hNG
  change carry q 2 = (q 1 + carry q 1) / 10 at hLow2
  change carry q (Q-1) = (q 1 + carry q (Q-2)) / 10 at hHigh1
  change nextColumns q Q 1 + 10 * (carry q 2 + carry q (Q-1)) =
    2 * q 1 + carry q 1 + carry q (Q-2) at hEmit1
  rw [hL1] at hLow2 hEmit1
  rw [hH1] at hHigh1 hEmit1
  rw [hOut1] at hEmit1
  have hCell1 : q 1 = 2 ∧ carry q 2 = 0 ∧
      carry q (Q-2) = 0 := by omega
  obtain ⟨hq1,hL2,hH2⟩ := hCell1
  have b2 := hq.2.2.1 2 (by omega)
  have bL3 := carry_bounded q Q hq.2.2.1 3 (by omega)
  have bH3 := carry_bounded q Q hq.2.2.1 (Q-3) (Nat.sub_le Q 3)
  obtain ⟨hLow3,hHigh2,hEmit2⟩ :=
    same_nongrowing_cell_balance q Q 2 hq (by omega) hNG
  change carry q 3 = (q 2 + carry q 2) / 10 at hLow3
  change carry q (Q-2) = (q 2 + carry q (Q-3)) / 10 at hHigh2
  change nextColumns q Q 2 + 10 * (carry q 3 + carry q (Q-2)) =
    2 * q 2 + carry q 2 + carry q (Q-3) at hEmit2
  rw [hL2] at hLow3 hEmit2
  rw [hH2] at hHigh2 hEmit2
  rw [hOut2] at hEmit2
  have hCell2 : q 2 = 3 ∧ carry q 3 = 0 ∧
      carry q (Q-3) = 0 := by omega
  obtain ⟨hq2,hL3,hH3⟩ := hCell2
  have b3 := hq.2.2.1 3 (by omega)
  have bL4 := carry_bounded q Q hq.2.2.1 4 (by omega)
  have bH4 := carry_bounded q Q hq.2.2.1 (Q-4) (Nat.sub_le Q 4)
  obtain ⟨hLow4,hHigh3,hEmit3⟩ :=
    same_nongrowing_cell_balance q Q 3 hq (by omega) hNG
  change carry q 4 = (q 3 + carry q 3) / 10 at hLow4
  change carry q (Q-3) = (q 3 + carry q (Q-4)) / 10 at hHigh3
  change nextColumns q Q 3 + 10 * (carry q 4 + carry q (Q-3)) =
    2 * q 3 + carry q 3 + carry q (Q-4) at hEmit3
  rw [hL3] at hLow4 hEmit3
  rw [hH3] at hHigh3 hEmit3
  rw [hOut3] at hEmit3
  have hCell3 : q 3 = 3 ∧ carry q 4 = 0 ∧
      carry q (Q-4) = 0 := by omega
  obtain ⟨hq3,hL4,hH4⟩ := hCell3
  have b4 := hq.2.2.1 4 (by omega)
  have bL5 := carry_bounded q Q hq.2.2.1 5 (by omega)
  have bH5 := carry_bounded q Q hq.2.2.1 (Q-5) (Nat.sub_le Q 5)
  obtain ⟨hLow5,hHigh4,hEmit4⟩ :=
    same_nongrowing_cell_balance q Q 4 hq (by omega) hNG
  change carry q 5 = (q 4 + carry q 4) / 10 at hLow5
  change carry q (Q-4) = (q 4 + carry q (Q-5)) / 10 at hHigh4
  change nextColumns q Q 4 + 10 * (carry q 5 + carry q (Q-4)) =
    2 * q 4 + carry q 4 + carry q (Q-5) at hEmit4
  rw [hL4] at hLow5 hEmit4
  rw [hH4] at hHigh4 hEmit4
  rw [hOut4] at hEmit4
  have hCell4 : q 4 = 2 ∧ carry q 5 = 0 ∧
      carry q (Q-5) = 0 := by omega
  obtain ⟨hq4,hL5,hH5⟩ := hCell4
  have b5 := hq.2.2.1 5 (by omega)
  have bL6 := carry_bounded q Q hq.2.2.1 6 (by omega)
  have bH6 := carry_bounded q Q hq.2.2.1 (Q-6) (Nat.sub_le Q 6)
  obtain ⟨hLow6,hHigh5,hEmit5⟩ :=
    same_nongrowing_cell_balance q Q 5 hq (by omega) hNG
  change carry q 6 = (q 5 + carry q 5) / 10 at hLow6
  change carry q (Q-5) = (q 5 + carry q (Q-6)) / 10 at hHigh5
  change nextColumns q Q 5 + 10 * (carry q 6 + carry q (Q-5)) =
    2 * q 5 + carry q 5 + carry q (Q-6) at hEmit5
  rw [hL5] at hLow6 hEmit5
  rw [hH5] at hHigh5 hEmit5
  rw [hOut5] at hEmit5
  have hCell5 : q 5 = 8 ∧ carry q 6 = 0 ∧
      carry q (Q-6) = 0 := by omega
  obtain ⟨hq5,hL6,hH6⟩ := hCell5
  have b6 := hq.2.2.1 6 (by omega)
  have bL7 := carry_bounded q Q hq.2.2.1 7 (by omega)
  have bH7 := carry_bounded q Q hq.2.2.1 (Q-7) (Nat.sub_le Q 7)
  obtain ⟨hLow7,hHigh6,hEmit6⟩ :=
    same_nongrowing_cell_balance q Q 6 hq (by omega) hNG
  change carry q 7 = (q 6 + carry q 6) / 10 at hLow7
  change carry q (Q-6) = (q 6 + carry q (Q-7)) / 10 at hHigh6
  change nextColumns q Q 6 + 10 * (carry q 7 + carry q (Q-6)) =
    2 * q 6 + carry q 6 + carry q (Q-7) at hEmit6
  rw [hL6] at hLow7 hEmit6
  rw [hH6] at hHigh6 hEmit6
  rw [hOut6] at hEmit6
  have hCell6 : q 6 = 8 ∧ carry q 7 = 0 ∧
      carry q (Q-7) = 1 := by omega
  obtain ⟨hq6,hL7,hH7⟩ := hCell6
  refine ⟨hQT,hNG,?_⟩
  simp only [hq0,hq1,hq2,hq3,hq4,hq5,hq6]

private theorem mask48_second_incoming_profile
    (u q : Nat → Nat) (U Q : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = Q)
    (hEdge : ∀ i, i < Q → nextColumns u U i = q i)
    (hQ : 8 ≤ Q)
    (hHead : [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [5,2,3,3,2,8,8]) :
    U = Q ∧ carry u U = 0 ∧
      [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,11,1,1,11,3,14] := by
  have h0 : q 0 = 5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hHead
  have h1 : q 1 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hHead
  have h2 : q 2 = 3 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hHead
  have h3 : q 3 = 3 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hHead
  have h4 : q 4 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hHead
  have h5 : q 5 = 8 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hHead
  have h6 : q 6 = 8 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hHead
  have hStart := five_leading_selected_triples_nongrowing u q U Q hu
    hWidth hEdge (by omega) ⟨h0,Or.inl ⟨h1,h2⟩⟩
  obtain ⟨hUFour,hUQ,hNG,hProfile⟩ := hStart
  have hBase : u 0 = 2 ∧ u 1 = 11 ∧ u 2 = 1 ∧
      carry u 3 = 0 ∧ carry u (U-3) = 0 := by
    rcases hProfile with hA | hB | hC
    · obtain ⟨_,_,hc,hl,hh⟩ := hA
      have hu0 : u 0 = 2 := congrArg (fun xs : List Nat => xs.getD 0 0) hc
      have hu1 : u 1 = 11 := congrArg (fun xs : List Nat => xs.getD 1 0) hc
      have hu2 : u 2 = 1 := congrArg (fun xs : List Nat => xs.getD 2 0) hc
      have hL3 : carry u 3 = 0 := congrArg (fun xs : List Nat => xs.getD 3 0) hl
      have hH3 : carry u (U-3) = 0 := congrArg (fun xs : List Nat => xs.getD 3 0) hh
      exact ⟨hu0,hu1,hu2,hL3,hH3⟩
    · have hWrong := hB.1
      omega
    · have hWrong := hC.1
      omega
  obtain ⟨hu0,hu1,hu2,hL3,hH3⟩ := hBase
  have hOut3 : nextColumns u U 3 = 3 :=
    (hEdge 3 (by omega)).trans h3
  have hOut4 : nextColumns u U 4 = 2 :=
    (hEdge 4 (by omega)).trans h4
  have hOut5 : nextColumns u U 5 = 8 :=
    (hEdge 5 (by omega)).trans h5
  have hOut6 : nextColumns u U 6 = 8 :=
    (hEdge 6 (by omega)).trans h6
  have b3 := hu.2.2.1 3 (by omega)
  have bL4 := carry_bounded u U hu.2.2.1 4 (by omega)
  have bH4 := carry_bounded u U hu.2.2.1 (U-4) (Nat.sub_le U 4)
  obtain ⟨hLow4,hHigh3,hEmit3⟩ :=
    same_nongrowing_cell_balance u U 3 hu (by omega) hNG
  change carry u 4 = (u 3 + carry u 3) / 10 at hLow4
  change carry u (U-3) = (u 3 + carry u (U-4)) / 10 at hHigh3
  change nextColumns u U 3 + 10 * (carry u 4 + carry u (U-3)) =
    2 * u 3 + carry u 3 + carry u (U-4) at hEmit3
  rw [hL3] at hLow4 hEmit3
  rw [hH3] at hHigh3 hEmit3
  rw [hOut3] at hEmit3
  have hCell3 : u 3 = 1 ∧ carry u 4 = 0 ∧
      carry u (U-4) = 1 := by omega
  obtain ⟨hu3,hL4,hH4⟩ := hCell3
  have b4 := hu.2.2.1 4 (by omega)
  have bL5 := carry_bounded u U hu.2.2.1 5 (by omega)
  have bH5 := carry_bounded u U hu.2.2.1 (U-5) (Nat.sub_le U 5)
  obtain ⟨hLow5,hHigh4,hEmit4⟩ :=
    same_nongrowing_cell_balance u U 4 hu (by omega) hNG
  change carry u 5 = (u 4 + carry u 4) / 10 at hLow5
  change carry u (U-4) = (u 4 + carry u (U-5)) / 10 at hHigh4
  change nextColumns u U 4 + 10 * (carry u 5 + carry u (U-4)) =
    2 * u 4 + carry u 4 + carry u (U-5) at hEmit4
  rw [hL4] at hLow5 hEmit4
  rw [hH4] at hHigh4 hEmit4
  rw [hOut4] at hEmit4
  have hCell4 : u 4 = 11 ∧ carry u 5 = 1 ∧
      carry u (U-5) = 0 := by omega
  obtain ⟨hu4,hL5,hH5⟩ := hCell4
  have b5 := hu.2.2.1 5 (by omega)
  have bL6 := carry_bounded u U hu.2.2.1 6 (by omega)
  have bH6 := carry_bounded u U hu.2.2.1 (U-6) (Nat.sub_le U 6)
  obtain ⟨hLow6,hHigh5,hEmit5⟩ :=
    same_nongrowing_cell_balance u U 5 hu (by omega) hNG
  change carry u 6 = (u 5 + carry u 5) / 10 at hLow6
  change carry u (U-5) = (u 5 + carry u (U-6)) / 10 at hHigh5
  change nextColumns u U 5 + 10 * (carry u 6 + carry u (U-5)) =
    2 * u 5 + carry u 5 + carry u (U-6) at hEmit5
  rw [hL5] at hLow6 hEmit5
  rw [hH5] at hHigh5 hEmit5
  rw [hOut5] at hEmit5
  have hCell5 : u 5 = 3 ∧ carry u 6 = 0 ∧
      carry u (U-6) = 1 := by omega
  obtain ⟨hu5,hL6,hH6⟩ := hCell5
  have b6 := hu.2.2.1 6 (by omega)
  have bL7 := carry_bounded u U hu.2.2.1 7 (by omega)
  have bH7 := carry_bounded u U hu.2.2.1 (U-7) (Nat.sub_le U 7)
  obtain ⟨hLow7,hHigh6,hEmit6⟩ :=
    same_nongrowing_cell_balance u U 6 hu (by omega) hNG
  change carry u 7 = (u 6 + carry u 6) / 10 at hLow7
  change carry u (U-6) = (u 6 + carry u (U-7)) / 10 at hHigh6
  change nextColumns u U 6 + 10 * (carry u 7 + carry u (U-6)) =
    2 * u 6 + carry u 6 + carry u (U-7) at hEmit6
  rw [hL6] at hLow7 hEmit6
  rw [hH6] at hHigh6 hEmit6
  rw [hOut6] at hEmit6
  have hCell6 : u 6 = 14 ∧ carry u 7 = 1 ∧
      carry u (U-7) = 0 := by omega
  obtain ⟨hu6,hL7,hH7⟩ := hCell6
  refine ⟨hUQ,hNG,?_⟩
  simp only [hu0,hu1,hu2,hu3,hu4,hu5,hu6]

private theorem mask48_third_incoming_profile
    (w v : Nat → Nat) (W V : Nat)
    (hw : Admissible W w) (hv : Admissible V v)
    (hWV : nextWidth w W = V)
    (hwv : ∀ i, i < V → nextColumns w W i = v i)
    (hOutWidth : 8 ≤ nextWidth v V)
    (hHead : [nextColumns v V 0,nextColumns v V 1,nextColumns v V 2,
      nextColumns v V 3,nextColumns v V 4,nextColumns v V 5,nextColumns v V 6] =
      [2,11,1,1,11,3,14]) :
    7 ≤ W ∧ 8 ≤ V ∧
      [v 0,v 1,v 2,v 3,v 4,v 5,v 6] = [1,5,10,10,5,1,17] := by
  have h0 : nextColumns v V 0 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hHead
  have h1 : nextColumns v V 1 = 11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hHead
  have h2 : nextColumns v V 2 = 1 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hHead
  have h3 : nextColumns v V 3 = 1 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hHead
  have h4 : nextColumns v V 4 = 11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hHead
  have h5 : nextColumns v V 5 = 3 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hHead
  have h6 : nextColumns v V 6 = 14 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hHead
  have hClock := two_incoming_two_eleven_clock w v W V hw hv hWV hwv
    (by omega) h0 h1
  have hData := hClock
  rcases hData with ⟨_,_,hWAdd,_,hNG,hv0,hv1,_,hL2,_,hH2,_,_,_⟩
  have hVEight : 8 ≤ V := by
    simpa only [nextWidth,hNG,if_true] using hOutWidth
  have hWSeven : 7 ≤ W := by omega
  have b2 := hv.2.2.1 2 (by omega)
  have bL3 := carry_bounded v V hv.2.2.1 3 (by omega)
  have bH3 := carry_bounded v V hv.2.2.1 (V-3) (Nat.sub_le V 3)
  obtain ⟨hLow3,hHigh2,hEmit2⟩ :=
    same_nongrowing_cell_balance v V 2 hv (by omega) hNG
  change carry v 3 = (v 2 + carry v 2) / 10 at hLow3
  change carry v (V-2) = (v 2 + carry v (V-3)) / 10 at hHigh2
  change nextColumns v V 2 + 10 * (carry v 3 + carry v (V-2)) =
    2 * v 2 + carry v 2 + carry v (V-3) at hEmit2
  rw [hL2] at hLow3 hEmit2
  rw [hH2] at hHigh2 hEmit2
  rw [h2] at hEmit2
  have hCell2 : v 2 = 10 ∧ carry v 3 = 1 ∧
      carry v (V-3) = 1 := by omega
  obtain ⟨hv2,hL3,hH3⟩ := hCell2
  have b3 := hv.2.2.1 3 (by omega)
  have bL4 := carry_bounded v V hv.2.2.1 4 (by omega)
  have bH4 := carry_bounded v V hv.2.2.1 (V-4) (Nat.sub_le V 4)
  obtain ⟨hLow4,hHigh3,hEmit3⟩ :=
    same_nongrowing_cell_balance v V 3 hv (by omega) hNG
  change carry v 4 = (v 3 + carry v 3) / 10 at hLow4
  change carry v (V-3) = (v 3 + carry v (V-4)) / 10 at hHigh3
  change nextColumns v V 3 + 10 * (carry v 4 + carry v (V-3)) =
    2 * v 3 + carry v 3 + carry v (V-4) at hEmit3
  rw [hL3] at hLow4 hEmit3
  rw [hH3] at hHigh3 hEmit3
  rw [h3] at hEmit3
  have hCell3 : v 3 = 10 ∧ carry v 4 = 1 ∧
      carry v (V-4) = 0 := by omega
  obtain ⟨hv3,hL4,hH4⟩ := hCell3
  have b4 := hv.2.2.1 4 (by omega)
  have bL5 := carry_bounded v V hv.2.2.1 5 (by omega)
  have bH5 := carry_bounded v V hv.2.2.1 (V-5) (Nat.sub_le V 5)
  obtain ⟨hLow5,hHigh4,hEmit4⟩ :=
    same_nongrowing_cell_balance v V 4 hv (by omega) hNG
  change carry v 5 = (v 4 + carry v 4) / 10 at hLow5
  change carry v (V-4) = (v 4 + carry v (V-5)) / 10 at hHigh4
  change nextColumns v V 4 + 10 * (carry v 5 + carry v (V-4)) =
    2 * v 4 + carry v 4 + carry v (V-5) at hEmit4
  rw [hL4] at hLow5 hEmit4
  rw [hH4] at hHigh4 hEmit4
  rw [h4] at hEmit4
  have hCell4 : v 4 = 5 ∧ carry v 5 = 0 ∧
      carry v (V-5) = 0 := by omega
  obtain ⟨hv4,hL5,hH5⟩ := hCell4
  have b5 := hv.2.2.1 5 (by omega)
  have bL6 := carry_bounded v V hv.2.2.1 6 (by omega)
  have bH6 := carry_bounded v V hv.2.2.1 (V-6) (Nat.sub_le V 6)
  obtain ⟨hLow6,hHigh5,hEmit5⟩ :=
    same_nongrowing_cell_balance v V 5 hv (by omega) hNG
  change carry v 6 = (v 5 + carry v 5) / 10 at hLow6
  change carry v (V-5) = (v 5 + carry v (V-6)) / 10 at hHigh5
  change nextColumns v V 5 + 10 * (carry v 6 + carry v (V-5)) =
    2 * v 5 + carry v 5 + carry v (V-6) at hEmit5
  rw [hL5] at hLow6 hEmit5
  rw [hH5] at hHigh5 hEmit5
  rw [h5] at hEmit5
  have hCell5 : v 5 = 1 ∧ carry v 6 = 0 ∧
      carry v (V-6) = 1 := by omega
  obtain ⟨hv5,hL6,hH6⟩ := hCell5
  have b6 := hv.2.2.1 6 (by omega)
  have bL7 := carry_bounded v V hv.2.2.1 7 (by omega)
  have bH7 := carry_bounded v V hv.2.2.1 (V-7) (Nat.sub_le V 7)
  obtain ⟨hLow7,hHigh6,hEmit6⟩ :=
    same_nongrowing_cell_balance v V 6 hv (by omega) hNG
  change carry v 7 = (v 6 + carry v 6) / 10 at hLow7
  change carry v (V-6) = (v 6 + carry v (V-7)) / 10 at hHigh6
  change nextColumns v V 6 + 10 * (carry v 7 + carry v (V-6)) =
    2 * v 6 + carry v 6 + carry v (V-7) at hEmit6
  rw [hL6] at hLow7 hEmit6
  rw [hH6] at hHigh6 hEmit6
  rw [h6] at hEmit6
  have hCell6 : v 6 = 17 ∧ carry v 7 = 1 ∧
      carry v (V-7) = 0 := by omega
  obtain ⟨hv6,hL7,hH7⟩ := hCell6
  refine ⟨hWSeven,hVEight,?_⟩
  simp only [hv0,hv1,hv2,hv3,hv4,hv5,hv6]

theorem four_incoming_mask48_impossible
    (w v u q t : Nat → Nat) (W V U Q T : Nat)
    (hw : Admissible W w) (hv : Admissible V v)
    (hu : Admissible U u) (hq : Admissible Q q)
    (hWV : nextWidth w W = V)
    (hVU : nextWidth v V = U)
    (hUQ : nextWidth u U = Q)
    (hQT : nextWidth q Q = T)
    (hwv : ∀ i, i < V → nextColumns w W i = v i)
    (hvu : ∀ i, i < U → nextColumns v V i = u i)
    (huq : ∀ i, i < Q → nextColumns u U i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 8 ≤ T)
    (hHead : [t 0,t 1,t 2,t 3,t 4,t 5,t 6] = [10,4,6,6,4,16,17]) :
    False := by
  obtain ⟨hQTEqual,_,hQHead⟩ :=
    mask48_first_incoming_profile q t Q T hq hQT hqt hT hHead
  have hQEight : 8 ≤ Q := by omega
  obtain ⟨hUQEqual,_,hUHead⟩ :=
    mask48_second_incoming_profile u q U Q hu hUQ huq hQEight hQHead
  have hUEight : 8 ≤ U := by omega
  have hVOutput :
      [nextColumns v V 0,nextColumns v V 1,nextColumns v V 2,
        nextColumns v V 3,nextColumns v V 4,nextColumns v V 5,nextColumns v V 6] =
      [2,11,1,1,11,3,14] := by
    rw [hvu 0 (by omega),hvu 1 (by omega),hvu 2 (by omega),
      hvu 3 (by omega),hvu 4 (by omega),hvu 5 (by omega),hvu 6 (by omega)]
    exact hUHead
  obtain ⟨hWSeven,hVEight,hVHead⟩ :=
    mask48_third_incoming_profile w v W V hw hv hWV hwv (by omega) hVOutput
  have hv0 : v 0 = 1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hVHead
  have hv1 : v 1 = 5 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hVHead
  have hv2 : v 2 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hVHead
  have hv3 : v 3 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hVHead
  have hv4 : v 4 = 5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hVHead
  have hv5 : v 5 = 1 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hVHead
  have hv6 : v 6 = 17 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hVHead
  have hBound := one_five_ten_ten_five_one_seventh_le_ten w W hw hWSeven
    ((hwv 0 (by omega)).trans hv0)
    ((hwv 1 (by omega)).trans hv1)
    ((hwv 2 (by omega)).trans hv2)
    ((hwv 3 (by omega)).trans hv3)
    ((hwv 4 (by omega)).trans hv4)
    ((hwv 5 (by omega)).trans hv5)
  have hSeventeen : nextColumns w W 6 = 17 :=
    (hwv 6 (by omega)).trans hv6
  omega

#print axioms one_five_ten_ten_five_one_seventh_le_ten
#print axioms four_incoming_mask48_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible

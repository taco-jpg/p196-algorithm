import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

/-!
SOURCE_ONLY_UNCOMPILED.
The existing two-edge2/11 clock theorem is reused directly.
Five further cells of the same nongrowing predecessor are forced uniquely.
The earlier edge and every clock premise remain explicit. No occurrence,
global exclusion, or original196 conclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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


theorem two_incoming_two_eleven_one_six_two_four_twelve_profile
    (v q : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hVQ : nextWidth v V = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hW : 7 ≤ nextWidth q Q)
    (hHead : [nextColumns q Q 0,nextColumns q Q 1,nextColumns q Q 2,
      nextColumns q Q 3,nextColumns q Q 4,nextColumns q Q 5,nextColumns q Q 6] =
      [2,11,1,6,2,4,12]) :
    TwoElevenIncomingClockProfile v q V Q ∧ 7 ≤ Q ∧
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [1,5,10,12,10,11,15] ∧
      [carry q 0,carry q 1,carry q 2,carry q 3,
        carry q 4,carry q 5,carry q 6,carry q 7] = [0,0,0,1,1,1,1,1] ∧
      [carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),
        carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =
        [0,0,1,1,1,1,1,1] := by
  have h0 : nextColumns q Q 0 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hHead
  have h1 : nextColumns q Q 1 = 11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hHead
  have h2 : nextColumns q Q 2 = 1 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hHead
  have h3 : nextColumns q Q 3 = 6 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hHead
  have h4 : nextColumns q Q 4 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hHead
  have h5 : nextColumns q Q 5 = 4 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hHead
  have h6 : nextColumns q Q 6 = 12 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hHead
  have hClock := two_incoming_two_eleven_clock v q V Q hv hq hVQ hvq (by omega) h0 h1
  have hData := hClock
  rcases hData with ⟨_, _, _, _, hNG, hq0, hq1, hL1, hL2, hH1, hH2, _, _, _⟩
  have hQ : 7 ≤ Q := by simpa only [nextWidth, hNG, if_true] using hW
  have hL0 : carry q 0 = 0 := rfl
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
  rw [h2] at hEmit2
  have hCell2 : q 2 = 10 ∧ carry q 3 = 1 ∧
      carry q (Q-3) = 1 := by omega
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
  rw [h3] at hEmit3
  have hCell3 : q 3 = 12 ∧ carry q 4 = 1 ∧
      carry q (Q-4) = 1 := by omega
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
  rw [h4] at hEmit4
  have hCell4 : q 4 = 10 ∧ carry q 5 = 1 ∧
      carry q (Q-5) = 1 := by omega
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
  rw [h5] at hEmit5
  have hCell5 : q 5 = 11 ∧ carry q 6 = 1 ∧
      carry q (Q-6) = 1 := by omega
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
  rw [h6] at hEmit6
  have hCell6 : q 6 = 15 ∧ carry q 7 = 1 ∧
      carry q (Q-7) = 1 := by omega
  obtain ⟨hq6,hL7,hH7⟩ := hCell6
  refine ⟨hClock,hQ,?_,?_,?_⟩
  · simp only [hq0,hq1,hq2,hq3,hq4,hq5,hq6]
  · simp only [hL0,hL1,hL2,hL3,hL4,hL5,hL6,hL7]
  · simp only [hNG,hH1,hH2,hH3,hH4,hH5,hH6,hH7]

#print axioms two_incoming_two_eleven_one_six_two_four_twelve_profile

end P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming

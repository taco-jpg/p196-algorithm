import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
import P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming

/-!
SOURCE_ONLY_UNCOMPILED.
This saved preparation proves the two physical growing-output bounds used
by the mask48 obstruction. The four-edge transport and actual original18
attachment are not asserted by this preparation file.
The saved finite graph is a necessary-prefix overapproximation, not an
occurrence witness. No graph enumeration is executed in these proofs.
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

#print axioms one_five_ten_ten_five_one_seventh_le_ten

end P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible

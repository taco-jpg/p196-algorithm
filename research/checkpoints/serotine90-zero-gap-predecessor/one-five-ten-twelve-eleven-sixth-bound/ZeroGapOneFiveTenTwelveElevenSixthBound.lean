import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_NATIVE_PENDING.
An admissible predecessor with output prefix [1,5,10,12,11] has
sixth output at most 15. The positive leading coefficient rules out
nongrowth. The actual carry recurrences bound the delayed summand
by 6; the other decimal summand is at most 9.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound

open DecimalDigits FoldedDecimal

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

theorem one_five_ten_twelve_eleven_sixth_le_fifteen
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 6 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 10)
    (h3 : nextColumns v V 3 = 12)
    (h4 : nextColumns v V 4 = 11) :
    nextColumns v V 5 ≤ 15 := by
  have b0 := hv.2.2.1 0 hv.1
  have b1 := hv.2.2.1 1 (by omega)
  have b2 := hv.2.2.1 2 (by omega)
  have b3 := hv.2.2.1 3 (by omega)
  have b4 := hv.2.2.1 4 (by omega)
  have hPositive := hv.2.1
  have hL0 : carry v 0 = 0 := rfl
  have bL1 := carry_bounded v V hv.2.2.1 1 (by omega)
  have bL2 := carry_bounded v V hv.2.2.1 2 (by omega)
  have bL3 := carry_bounded v V hv.2.2.1 3 (by omega)
  have bL4 := carry_bounded v V hv.2.2.1 4 (by omega)
  have bL5 := carry_bounded v V hv.2.2.1 5 (by omega)
  have bH1 := carry_bounded v V hv.2.2.1 (V-1) (Nat.sub_le V 1)
  have bH2 := carry_bounded v V hv.2.2.1 (V-2) (Nat.sub_le V 2)
  have bH3 := carry_bounded v V hv.2.2.1 (V-3) (Nat.sub_le V 3)
  have bH4 := carry_bounded v V hv.2.2.1 (V-4) (Nat.sub_le V 4)
  have bH5 := carry_bounded v V hv.2.2.1 (V-5) (Nat.sub_le V 5)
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
  obtain ⟨hLow2, hHigh1⟩ := folded_carry_transition v V 1 (by omega) hv.2.2.2.1
  change carry v 2 = (v 1 + carry v 1) / 10 at hLow2
  rw [hIndex1] at hHigh1
  have hEmit1 := growing_next_emission v V 0 hv (by omega) hG
  change nextColumns v V 1 =
    (v 1 + carry v 1) % 10 + (v 0 + carry v (V-1)) % 10 at hEmit1
  rw [h1, hv0, hL1] at hEmit1
  have hv1 : v 1 = 4 + 9 * carry v 2 := by omega
  have hIndex2 : V-1-2 = V-3 := by omega
  obtain ⟨hLow3, hHigh2⟩ := folded_carry_transition v V 2 (by omega) hv.2.2.2.1
  change carry v 3 = (v 2 + carry v 2) / 10 at hLow3
  rw [hIndex2] at hHigh2
  have hEmit2 := growing_next_emission v V 1 hv (by omega) hG
  change nextColumns v V 2 =
    (v 2 + carry v 2) % 10 + (v 1 + carry v (V-2)) % 10 at hEmit2
  rw [h2] at hEmit2
  have hv2 : v 2 = 6 + 9 * carry v 3 := by omega
  have hIndex3 : V-1-3 = V-4 := by omega
  obtain ⟨hLow4, hHigh3⟩ := folded_carry_transition v V 3 (by omega) hv.2.2.2.1
  change carry v 4 = (v 3 + carry v 3) / 10 at hLow4
  rw [hIndex3] at hHigh3
  have hEmit3 := growing_next_emission v V 2 hv (by omega) hG
  change nextColumns v V 3 =
    (v 3 + carry v 3) % 10 + (v 2 + carry v (V-3)) % 10 at hEmit3
  rw [h3] at hEmit3
  have hv3 : v 3 = 6 + 9 * carry v 4 := by omega
  have hIndex4 : V-1-4 = V-5 := by omega
  obtain ⟨hLow5, hHigh4⟩ := folded_carry_transition v V 4 (by omega) hv.2.2.2.1
  change carry v 5 = (v 4 + carry v 4) / 10 at hLow5
  rw [hIndex4] at hHigh4
  have hEmit4 := growing_next_emission v V 3 hv (by omega) hG
  change nextColumns v V 4 =
    (v 4 + carry v 4) % 10 + (v 3 + carry v (V-4)) % 10 at hEmit4
  rw [h4] at hEmit4
  have hv4 : v 4 = 5 + 9 * carry v 5 := by omega
  have hDelayedBound : (v 4 + carry v (V-5)) % 10 ≤ 6 := by omega
  have hUnitsBound : (v 5 + carry v 5) % 10 ≤ 9 := by omega
  have hEmit5 := growing_next_emission v V 4 hv (by omega) hG
  change nextColumns v V 5 =
    (v 5 + carry v 5) % 10 + (v 4 + carry v (V-5)) % 10 at hEmit5
  omega

theorem one_five_ten_twelve_eleven_sixteen_false
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 6 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 10)
    (h3 : nextColumns v V 3 = 12)
    (h4 : nextColumns v V 4 = 11)
    (h5 : nextColumns v V 5 = 16) :
    False := by
  have hBound :=
    one_five_ten_twelve_eleven_sixth_le_fifteen v V hv hV h0 h1 h2 h3 h4
  omega

#print axioms one_five_ten_twelve_eleven_sixth_le_fifteen
#print axioms one_five_ten_twelve_eleven_sixteen_false

end P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound

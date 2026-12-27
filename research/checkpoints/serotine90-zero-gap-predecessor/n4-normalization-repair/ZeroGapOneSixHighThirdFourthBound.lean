import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_NATIVE_PENDING.
An admissible predecessor of output head1,6,13 or1,6,14 has fourth
output at least7. Positive leading coefficient excludes the nongrowing
clock; reflected carry equations then bound the delayed fourth summand. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound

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

theorem one_six_high_third_forces_fourth_at_least_seven
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 4 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 6)
    (h2 : nextColumns v V 2 = 13 ∨ nextColumns v V 2 = 14) :
    7 ≤ nextColumns v V 3 := by
  have b0 := hv.2.2.1 0 hv.1
  have b1 := hv.2.2.1 1 (by omega)
  have b2 := hv.2.2.1 2 (by omega)
  have hPositive := hv.2.1
  have hL0 : carry v 0 = 0 := rfl
  have bL1 := carry_bounded v V hv.2.2.1 1 (by omega)
  have bL2 := carry_bounded v V hv.2.2.1 2 (by omega)
  have bH1 := carry_bounded v V hv.2.2.1 (V-1) (Nat.sub_le V 1)
  have bH2 := carry_bounded v V hv.2.2.1 (V-2) (Nat.sub_le V 2)
  have bH3 := carry_bounded v V hv.2.2.1 (V-3) (Nat.sub_le V 3)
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
  have hIndex2 : V-1-2 = V-3 := by omega
  obtain ⟨hLow2, hHigh1⟩ := folded_carry_transition v V 1 (by omega) hv.2.2.2.1
  simp only [Nat.reduceAdd, hL1] at hLow2
  rw [hIndex1] at hHigh1
  have hEmit1 := growing_next_emission v V 0 hv (by omega) hG
  simp only [Nat.zero_add, h0, h1, hv0, hL1] at hEmit1
  have hFirstCases :
      (v 1 = 5 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨
      (v 1 = 14 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1) := by
    omega
  have hHigh2 := (folded_carry_transition v V 2 (by omega) hv.2.2.2.1).2
  rw [hIndex2] at hHigh2
  have hEmit2 := growing_next_emission v V 1 hv (by omega) hG
  simp only [Nat.reduceAdd] at hEmit2
  have hDelayedLower : 7 ≤ (v 2 + carry v (V-3)) % 10 := by omega
  have hEmit3 := growing_next_emission v V 2 hv (by omega) hG
  simp only [Nat.reduceAdd] at hEmit3
  omega

#print axioms one_six_high_third_forces_fourth_at_least_seven

end P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound

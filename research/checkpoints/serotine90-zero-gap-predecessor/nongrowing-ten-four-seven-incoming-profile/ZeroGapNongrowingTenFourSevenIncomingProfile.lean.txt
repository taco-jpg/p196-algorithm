import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A genuine nongrowing SAME edge with target prefix10,4+9*a,7+9*b,4,9
satisfies one of six necessary correlated input/carry profiles.
No occurrence, full-row realization, or additional actual ancestor is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def NongrowingTenFourSevenProfile (u : Nat → Nat) (U a b : Nat) : Prop :=
  (a = 0 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4] = [5, 2, 3, 12, 4] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5] =
      [0, 0, 0, 0, 1, 0] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3),
        carry u (U-4), carry u (U-5)] = [0, 0, 0, 1, 0, 0]) ∨
  (a = 0 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4] = [5, 2, 3, 12, 9] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5] =
      [0, 0, 0, 0, 1, 1] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3),
        carry u (U-4), carry u (U-5)] = [0, 0, 0, 1, 0, 0]) ∨
  (a = 0 ∧ b = 1 ∧
    [u 0, u 1, u 2, u 3, u 4] = [5, 2, 8, 2, 4] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5] =
      [0, 0, 0, 0, 0, 0] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3),
        carry u (U-4), carry u (U-5)] = [0, 0, 0, 0, 0, 1]) ∨
  (a = 1 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4] = [5, 6, 13, 11, 14] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5] =
      [0, 0, 0, 1, 1, 1] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3),
        carry u (U-4), carry u (U-5)] = [0, 0, 1, 1, 1, 0]) ∨
  (a = 1 ∧ b = 1 ∧
    [u 0, u 1, u 2, u 3, u 4] = [5, 6, 18, 1, 9] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5] =
      [0, 0, 0, 1, 0, 0] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3),
        carry u (U-4), carry u (U-5)] = [0, 0, 1, 0, 1, 1]) ∨
  (a = 1 ∧ b = 1 ∧
    [u 0, u 1, u 2, u 3, u 4] = [5, 6, 18, 1, 14] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5] =
      [0, 0, 0, 1, 0, 1] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3),
        carry u (U-4), carry u (U-5)] = [0, 0, 1, 0, 1, 1])

private theorem nongrowing_cell_balance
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

theorem nongrowing_ten_four_seven_incoming_profile
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (hNG : carry u U = 0)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b)
    (h3 : t 3 = 4)
    (h4 : t 4 = 9) :
    5 ≤ U ∧ 5 ≤ T ∧ U = T ∧ NongrowingTenFourSevenProfile u U a b := by
  have hUpos : 0 < U := hu.1
  have hUT : U = T := by
    simpa only [nextWidth, hNG, if_true] using hWidth
  have hl0 : carry u 0 = 0 := rfl
  have hOut0 : nextColumns u U 0 = 10 :=
    (hEdge 0 (by omega)).trans h0
  have hu0Bound : u 0 ≤ 18 := hu.2.2.1 0 hUpos
  have hl1Bound : carry u 1 ≤ 1 :=
    carry_bounded u U hu.2.2.1 1 (by omega)
  have hr1Bound : carry u (U-1) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-1) (Nat.sub_le U 1)
  obtain ⟨hLow1, hHigh0, hEmit0⟩ :=
    nongrowing_cell_balance u U 0 hu hUpos hNG
  change carry u 1 = (u 0 + carry u 0) / 10 at hLow1
  change carry u U = (u 0 + carry u (U-1)) / 10 at hHigh0
  change nextColumns u U 0 + 10 * (carry u 1 + carry u U) =
    2 * u 0 + carry u 0 + carry u (U-1) at hEmit0
  rw [hl0, Nat.add_zero] at hLow1 hEmit0
  rw [hNG] at hHigh0 hEmit0
  rw [hOut0] at hEmit0
  have hu0 : u 0 = 5 := by omega
  have hl1 : carry u 1 = 0 := by omega
  have hr1 : carry u (U-1) = 0 := by omega
  have hU2 : 2 ≤ U := by
    by_cases hOne : U = 1
    · have hParity := hu.2.2.2.2 0 hUpos (by omega)
      rw [hu0] at hParity
      omega
    · omega
  have hOut1 : nextColumns u U 1 = 4+9*a :=
    (hEdge 1 (by omega)).trans h1
  have hu1Bound : u 1 ≤ 18 := hu.2.2.1 1 (by omega)
  have hl2Bound : carry u 2 ≤ 1 :=
    carry_bounded u U hu.2.2.1 2 (by omega)
  have hr2Bound : carry u (U-2) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-2) (Nat.sub_le U 2)
  obtain ⟨hLow2, hHigh1, hEmit1⟩ :=
    nongrowing_cell_balance u U 1 hu (by omega) hNG
  change carry u 2 = (u 1 + carry u 1) / 10 at hLow2
  change carry u (U-1) = (u 1 + carry u (U-2)) / 10 at hHigh1
  change nextColumns u U 1 + 10 * (carry u 2 + carry u (U-1)) =
    2 * u 1 + carry u 1 + carry u (U-2) at hEmit1
  rw [hl1, Nat.add_zero] at hLow2 hEmit1
  rw [hr1] at hHigh1 hEmit1
  rw [hOut1] at hEmit1
  have hSecond :
      u 1 = 2+4*a ∧ carry u 2 = 0 ∧ carry u (U-2) = a := by
    have hCases : a = 0 ∨ a = 1 := by omega
    rcases hCases with ha0 | ha1
    · refine ⟨?_, ?_, ?_⟩ <;> omega
    · refine ⟨?_, ?_, ?_⟩ <;> omega
  have hU3 : 3 ≤ U := by
    by_cases hTwo : U = 2
    · have hSym : u 0 = u (U-1) := by
        simpa only [Nat.sub_zero] using hu.2.2.2.1 0 hUpos
      have hIndex : U-1 = 1 := by omega
      rw [hIndex, hu0, hSecond.1] at hSym
      omega
    · omega
  have hOut2 : nextColumns u U 2 = 7+9*b :=
    (hEdge 2 (by omega)).trans h2
  have hu2Bound : u 2 ≤ 18 := hu.2.2.1 2 (by omega)
  have hl3Bound : carry u 3 ≤ 1 :=
    carry_bounded u U hu.2.2.1 3 (by omega)
  have hr3Bound : carry u (U-3) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-3) (Nat.sub_le U 3)
  obtain ⟨hLow3, hHigh2, hEmit2⟩ :=
    nongrowing_cell_balance u U 2 hu (by omega) hNG
  change carry u 3 = (u 2 + carry u 2) / 10 at hLow3
  change carry u (U-2) = (u 2 + carry u (U-3)) / 10 at hHigh2
  change nextColumns u U 2 + 10 * (carry u 3 + carry u (U-2)) =
    2 * u 2 + carry u 2 + carry u (U-3) at hEmit2
  rw [hSecond.2.1, Nat.add_zero] at hLow3 hEmit2
  rw [hSecond.2.2] at hHigh2 hEmit2
  rw [hOut2] at hEmit2
  have hThird :
      u 2 = 3+10*a+5*b ∧ carry u 3 = a ∧ carry u (U-3)+b = 1 := by
    have hACases : a = 0 ∨ a = 1 := by omega
    have hBCases : b = 0 ∨ b = 1 := by omega
    rcases hACases with ha0 | ha1 <;> rcases hBCases with hb0 | hb1
    all_goals
      refine ⟨?_, ?_, ?_⟩ <;> omega
  have hU5 : 5 ≤ U := by
    by_cases hThree : U = 3
    · have hSym := hu.2.2.2.1 2 (by omega)
      have hIndex : U-1-2 = 0 := by omega
      rw [hIndex, hu0, hThird.1] at hSym
      omega
    · by_cases hFour : U = 4
      · have hSym := hu.2.2.2.1 2 (by omega)
        have hIndex : U-1-2 = 1 := by omega
        rw [hIndex, hSecond.1, hThird.1] at hSym
        omega
      · omega
  have hOut3 : nextColumns u U 3 = 4 :=
    (hEdge 3 (by omega)).trans h3
  have hOut4 : nextColumns u U 4 = 9 :=
    (hEdge 4 (by omega)).trans h4
  have hu3Bound : u 3 ≤ 18 := hu.2.2.1 3 (by omega)
  have hu4Bound : u 4 ≤ 18 := hu.2.2.1 4 (by omega)
  have hl4Bound : carry u 4 ≤ 1 :=
    carry_bounded u U hu.2.2.1 4 (by omega)
  have hl5Bound : carry u 5 ≤ 1 :=
    carry_bounded u U hu.2.2.1 5 (by omega)
  have hr4Bound : carry u (U-4) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-4) (Nat.sub_le U 4)
  have hr5Bound : carry u (U-5) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-5) (Nat.sub_le U 5)
  obtain ⟨hLow4, hHigh3, hEmit3⟩ :=
    nongrowing_cell_balance u U 3 hu (by omega) hNG
  change carry u 4 = (u 3 + carry u 3) / 10 at hLow4
  change carry u (U-3) = (u 3 + carry u (U-4)) / 10 at hHigh3
  change nextColumns u U 3 + 10 * (carry u 4 + carry u (U-3)) =
    2 * u 3 + carry u 3 + carry u (U-4) at hEmit3
  rw [hOut3] at hEmit3
  obtain ⟨hLow5, hHigh4, hEmit4⟩ :=
    nongrowing_cell_balance u U 4 hu (by omega) hNG
  change carry u 5 = (u 4 + carry u 4) / 10 at hLow5
  change carry u (U-4) = (u 4 + carry u (U-5)) / 10 at hHigh4
  change nextColumns u U 4 + 10 * (carry u 5 + carry u (U-4)) =
    2 * u 4 + carry u 4 + carry u (U-5) at hEmit4
  rw [hOut4] at hEmit4
  refine ⟨hU5, by omega, hUT, ?_⟩
  unfold NongrowingTenFourSevenProfile
  have hu1Form := hSecond.1
  have hl2 := hSecond.2.1
  have hr2Form := hSecond.2.2
  have hu2Form := hThird.1
  have hl3Form := hThird.2.1
  have hr3Form := hThird.2.2
  have hACases : a = 0 ∨ a = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hACases with ha0 | ha1 <;> rcases hBCases with hb0 | hb1
  · have hu1 : u 1 = 2 := by omega
    have hu2 : u 2 = 3 := by omega
    have hl3 : carry u 3 = 0 := by omega
    have hr2 : carry u (U-2) = 0 := by omega
    have hr3 : carry u (U-3) = 1 := by omega
    rw [hl3] at hLow4 hEmit3
    rw [hr3] at hHigh3 hEmit3
    have hu3 : u 3 = 12 := by omega
    have hl4 : carry u 4 = 1 := by omega
    have hr4 : carry u (U-4) = 0 := by omega
    rw [hl4] at hLow5 hEmit4
    rw [hr4] at hHigh4 hEmit4
    have hr5 : carry u (U-5) = 0 := by omega
    have hu4Form : u 4 = 4+5*carry u 5 := by omega
    have hCases : carry u 5 = 0 ∨ carry u 5 = 1 := by omega
    rcases hCases with hl5 | hl5
    · have hu4 : u 4 = 4 := by omega
      refine Or.inl ?_
      refine ⟨ha0, hb0, ?_, ?_, ?_⟩
      · simp only [hu0, hu1, hu2, hu3, hu4]
      · simp only [hl0, hl1, hl2, hl3, hl4, hl5]
      · simp only [hNG, hr1, hr2, hr3, hr4, hr5]
    · have hu4 : u 4 = 9 := by omega
      refine Or.inr (Or.inl ?_)
      refine ⟨ha0, hb0, ?_, ?_, ?_⟩
      · simp only [hu0, hu1, hu2, hu3, hu4]
      · simp only [hl0, hl1, hl2, hl3, hl4, hl5]
      · simp only [hNG, hr1, hr2, hr3, hr4, hr5]
  · have hu1 : u 1 = 2 := by omega
    have hu2 : u 2 = 8 := by omega
    have hl3 : carry u 3 = 0 := by omega
    have hr2 : carry u (U-2) = 0 := by omega
    have hr3 : carry u (U-3) = 0 := by omega
    rw [hl3] at hLow4 hEmit3
    rw [hr3] at hHigh3 hEmit3
    have hu3 : u 3 = 2 := by omega
    have hl4 : carry u 4 = 0 := by omega
    have hr4 : carry u (U-4) = 0 := by omega
    rw [hl4] at hLow5 hEmit4
    rw [hr4] at hHigh4 hEmit4
    have hu4 : u 4 = 4 := by omega
    have hl5 : carry u 5 = 0 := by omega
    have hr5 : carry u (U-5) = 1 := by omega
    refine Or.inr (Or.inr (Or.inl ?_))
    refine ⟨ha0, hb1, ?_, ?_, ?_⟩
    · simp only [hu0, hu1, hu2, hu3, hu4]
    · simp only [hl0, hl1, hl2, hl3, hl4, hl5]
    · simp only [hNG, hr1, hr2, hr3, hr4, hr5]
  · have hu1 : u 1 = 6 := by omega
    have hu2 : u 2 = 13 := by omega
    have hl3 : carry u 3 = 1 := by omega
    have hr2 : carry u (U-2) = 1 := by omega
    have hr3 : carry u (U-3) = 1 := by omega
    rw [hl3] at hLow4 hEmit3
    rw [hr3] at hHigh3 hEmit3
    have hu3 : u 3 = 11 := by omega
    have hl4 : carry u 4 = 1 := by omega
    have hr4 : carry u (U-4) = 1 := by omega
    rw [hl4] at hLow5 hEmit4
    rw [hr4] at hHigh4 hEmit4
    have hu4 : u 4 = 14 := by omega
    have hl5 : carry u 5 = 1 := by omega
    have hr5 : carry u (U-5) = 0 := by omega
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    refine ⟨ha1, hb0, ?_, ?_, ?_⟩
    · simp only [hu0, hu1, hu2, hu3, hu4]
    · simp only [hl0, hl1, hl2, hl3, hl4, hl5]
    · simp only [hNG, hr1, hr2, hr3, hr4, hr5]
  · have hu1 : u 1 = 6 := by omega
    have hu2 : u 2 = 18 := by omega
    have hl3 : carry u 3 = 1 := by omega
    have hr2 : carry u (U-2) = 1 := by omega
    have hr3 : carry u (U-3) = 0 := by omega
    rw [hl3] at hLow4 hEmit3
    rw [hr3] at hHigh3 hEmit3
    have hu3 : u 3 = 1 := by omega
    have hl4 : carry u 4 = 0 := by omega
    have hr4 : carry u (U-4) = 1 := by omega
    rw [hl4] at hLow5 hEmit4
    rw [hr4] at hHigh4 hEmit4
    have hr5 : carry u (U-5) = 1 := by omega
    have hu4Form : u 4 = 9+5*carry u 5 := by omega
    have hCases : carry u 5 = 0 ∨ carry u 5 = 1 := by omega
    rcases hCases with hl5 | hl5
    · have hu4 : u 4 = 9 := by omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      refine ⟨ha1, hb1, ?_, ?_, ?_⟩
      · simp only [hu0, hu1, hu2, hu3, hu4]
      · simp only [hl0, hl1, hl2, hl3, hl4, hl5]
      · simp only [hNG, hr1, hr2, hr3, hr4, hr5]
    · have hu4 : u 4 = 14 := by omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      refine ⟨ha1, hb1, ?_, ?_, ?_⟩
      · simp only [hu0, hu1, hu2, hu3, hu4]
      · simp only [hl0, hl1, hl2, hl3, hl4, hl5]
      · simp only [hNG, hr1, hr2, hr3, hr4, hr5]

#print axioms nongrowing_ten_four_seven_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile

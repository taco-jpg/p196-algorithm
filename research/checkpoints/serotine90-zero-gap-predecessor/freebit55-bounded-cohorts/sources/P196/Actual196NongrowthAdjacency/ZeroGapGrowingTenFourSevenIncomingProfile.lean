import P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles

/-!
SOURCE_ONLY_NATIVE_PENDING.
A genuine growing SAME edge with target prefix10,4+9*a,7+9*b forces a=b=0.
The input width and every displayed carry are derived on that same admissible row.
No occurrence or realizability assertion is made; no actual-orbit ancestor is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem growing_ten_four_seven_incoming_profile
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (hG : carry u U = 1)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b) :
    3 ≤ U ∧ 4 ≤ T ∧ a = 0 ∧ b = 0 ∧
    u 0 = 9 ∧ u 1 = 14 ∧
    ∃ r : Nat, r ≤ 1 ∧ u 2 = 2+9*r ∧
      [carry u 0, carry u 1, carry u 2, carry u 3] = [0, 0, 1, r] ∧
      [carry u U, carry u (U-1), carry u (U-2)] = [1, 1, r] := by
  have hUpos : 0 < U := hu.1
  have hUT : U+1 = T := by
    simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hWidth
  have hOut0 : nextColumns u U 0 = 10 :=
    (hEdge 0 (by omega)).trans h0
  have hu0Bound : u 0 ≤ 18 := hu.2.2.1 0 hUpos
  have hl1Bound : carry u 1 ≤ 1 :=
    carry_bounded u U hu.2.2.1 1 (by omega)
  have hOuter := next_column_overflow_outer u U hUpos hG
  rw [hOut0] at hOuter
  have hu0 : u 0 = 9 := by omega
  have hl0 : carry u 0 = 0 := rfl
  have hl1 : carry u 1 = 0 := by omega
  have hr1Bound : carry u (U-1) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-1) (Nat.sub_le U 1)
  have hBack0 : 1 = (u 0 + carry u (U-1)) / 10 := by
    simpa only [Nat.sub_zero, hG] using
      (folded_carry_transition u U 0 hUpos hu.2.2.2.1).2
  rw [hu0] at hBack0
  have hr1 : carry u (U-1) = 1 := by omega
  have hU2 : 2 ≤ U := by
    by_cases hOne : U = 1
    · have hTopOne : carry u 1 = 1 := by
        simpa only [hOne] using hG
      omega
    · omega
  have hOut1 : nextColumns u U 1 = 4+9*a :=
    (hEdge 1 (by omega)).trans h1
  have hSecondBound :=
    growing_outer_ten_second_le_nine u U hu hG hOut0
  have ha0 : a = 0 := by omega
  have hOut1Four : nextColumns u U 1 = 4 := by
    simpa only [ha0, Nat.mul_zero, Nat.add_zero] using hOut1
  have hu1Bound : u 1 ≤ 18 := hu.2.2.1 1 (by omega)
  have hl2Bound : carry u 2 ≤ 1 :=
    carry_bounded u U hu.2.2.1 2 (by omega)
  have hr2Bound : carry u (U-2) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-2) (Nat.sub_le U 2)
  have hBack1 := (folded_carry_transition u U 1 (by omega) hu.2.2.2.1).2
  change carry u (U-1) = (u 1 + carry u (U-1-1)) / 10 at hBack1
  have hIndex2 : U-1-1 = U-2 := by omega
  rw [hIndex2, hr1] at hBack1
  have hStep1 := next_column_overflow_interior u U 1
    (by omega) (by omega) hu.2.2.2.1 hG
  change nextColumns u U 1 + 10 * (carry u 2 + carry u (U-1+1)) =
    u 1 + u 0 + carry u 1 + carry u (U-1) at hStep1
  have hIndexTop : U-1+1 = U := by omega
  rw [hOut1Four, hIndexTop, hG, hu0, hl1, hr1] at hStep1
  have hu1 : u 1 = 14 := by omega
  have hl2 : carry u 2 = 1 := by
    change (u 1 + carry u 1) / 10 = 1
    rw [hu1, hl1]
  have hU3 : 3 ≤ U := by
    by_cases hTwo : U = 2
    · have hSym : u 0 = u (U-1) := by
        simpa only [Nat.sub_zero] using hu.2.2.2.1 0 hUpos
      have hIndex : U-1 = 1 := by omega
      have hImpossible : (9 : Nat) = 14 := by
        simpa only [hIndex, hu0, hu1] using hSym
      omega
    · omega
  have hOut2 : nextColumns u U 2 = 7+9*b :=
    (hEdge 2 (by omega)).trans h2
  have hu2Bound : u 2 ≤ 18 := hu.2.2.1 2 (by omega)
  have hl3Bound : carry u 3 ≤ 1 :=
    carry_bounded u U hu.2.2.1 3 (by omega)
  have hr3Bound : carry u (U-3) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-3) (Nat.sub_le U 3)
  have hLow3 : carry u 3 = (u 2 + 1) / 10 := by
    change (u 2 + carry u 2) / 10 = (u 2 + 1) / 10
    rw [hl2]
  have hBack2 := (folded_carry_transition u U 2 (by omega) hu.2.2.2.1).2
  change carry u (U-2) = (u 2 + carry u (U-1-2)) / 10 at hBack2
  have hIndex3 : U-1-2 = U-3 := by omega
  rw [hIndex3] at hBack2
  have hStep2 := next_column_overflow_interior u U 2
    (by omega) (by omega) hu.2.2.2.1 hG
  change nextColumns u U 2 + 10 * (carry u 3 + carry u (U-2+1)) =
    u 2 + u 1 + carry u 2 + carry u (U-2) at hStep2
  have hIndexPrevious : U-2+1 = U-1 := by omega
  rw [hOut2, hIndexPrevious, hu1, hl2, hr1] at hStep2
  have hb0 : b = 0 := by
    have hCases : carry u 3 = 0 ∨ carry u 3 = 1 := by omega
    rcases hCases with hZero | hOne
    · rw [hZero] at hStep2 hLow3
      omega
    · rw [hOne] at hStep2 hLow3
      omega
  rw [hb0, Nat.mul_zero, Nat.add_zero] at hStep2
  have hThird :
      u 2 = 2+9*carry u (U-2) ∧ carry u 3 = carry u (U-2) := by
    have hCases : carry u (U-2) = 0 ∨ carry u (U-2) = 1 := by omega
    rcases hCases with hZero | hOne
    · rw [hZero] at hStep2 hBack2
      constructor <;> omega
    · rw [hOne] at hStep2 hBack2
      constructor <;> omega
  refine ⟨hU3, by omega, ha0, hb0, hu0, hu1,
    carry u (U-2), hr2Bound, hThird.1, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hThird.2]
  · simp only [hG, hr1]

#print axioms growing_ten_four_seven_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile

import P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile
import P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.
Necessary five-cell profiles for the same actual incoming edge.
Both clock branches keep every correlated coefficient and carry port.
No full-row realization, occurrence, or extra actual ancestor is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def GrowingTenFourSevenFiveCellProfile (u : Nat → Nat) (U a b : Nat) : Prop :=
  a = 0 ∧ b = 0 ∧
  ∃ r s e z : Nat, r ≤ 1 ∧ s ≤ 1 ∧ e ≤ 1 ∧ z ≤ 1 ∧
    [u 0, u 1, u 2, u 3, u 4] = [9, 14, 2+9*r, 2+9*s, 7+9*e] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5] =
      [0, 0, 1, r, s, e] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3),
        carry u (U-4), carry u (U-5)] = [1, 1, r, s, e, z]

private theorem growing_five_cell_profile
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (hG : carry u U = 1)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b)
    (h3 : t 3 = 4)
    (h4 : t 4 = 9) :
    5 ≤ U ∧ 6 ≤ T ∧ U+1 = T ∧ GrowingTenFourSevenFiveCellProfile u U a b := by
  obtain ⟨hU3, hT4, ha0, hb0, hu0, hu1, r, hr, hu2, hLow, hHigh⟩ :=
    growing_ten_four_seven_incoming_profile
      u t U T a b hu hWidth hEdge hG ha hb h0 h1 h2
  obtain ⟨hl0, hLowTail1⟩ := List.cons.inj hLow
  obtain ⟨hl1, hLowTail2⟩ := List.cons.inj hLowTail1
  obtain ⟨hl2, hLowTail3⟩ := List.cons.inj hLowTail2
  have hl3 : carry u 3 = r := (List.cons.inj hLowTail3).1
  obtain ⟨hTop, hHighTail1⟩ := List.cons.inj hHigh
  obtain ⟨hr1, hHighTail2⟩ := List.cons.inj hHighTail1
  have hr2 : carry u (U-2) = r := (List.cons.inj hHighTail2).1
  have hUT : U+1 = T := by
    simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hWidth
  have hU5 : 5 ≤ U := by
    by_cases hThree : U = 3
    · have hSym : u 0 = u (U-1) := by
        simpa only [Nat.sub_zero] using hu.2.2.2.1 0 hu.1
      have hIndex : U-1 = 2 := by omega
      rw [hIndex, hu0, hu2] at hSym
      omega
    · by_cases hFour : U = 4
      · have hSym := hu.2.2.2.1 1 (by omega)
        have hIndex : U-1-1 = 2 := by omega
        rw [hIndex, hu1, hu2] at hSym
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
  have hr3Bound : carry u (U-3) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-3) (Nat.sub_le U 3)
  have hr4Bound : carry u (U-4) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-4) (Nat.sub_le U 4)
  have hr5Bound : carry u (U-5) ≤ 1 :=
    carry_bounded u U hu.2.2.1 (U-5) (Nat.sub_le U 5)
  have hBack3 := (folded_carry_transition u U 3 (by omega) hu.2.2.2.1).2
  change carry u (U-3) = (u 3 + carry u (U-1-3)) / 10 at hBack3
  have hIndex4 : U-1-3 = U-4 := by omega
  rw [hIndex4] at hBack3
  have hStep3 := next_column_overflow_interior u U 3
    (by omega) (by omega) hu.2.2.2.1 hG
  change nextColumns u U 3 + 10 * (carry u 4 + carry u (U-3+1)) =
    u 3 + u 2 + carry u 3 + carry u (U-3) at hStep3
  have hIndexPrevious2 : U-3+1 = U-2 := by omega
  rw [hOut3, hIndexPrevious2, hr2, hu2, hl3] at hStep3
  have hFourth :
      u 3 = 2+9*carry u (U-3) ∧ carry u 4 = carry u (U-3) := by
    have hCases : carry u (U-3) = 0 ∨ carry u (U-3) = 1 := by omega
    rcases hCases with hZero | hOne
    · rw [hZero] at hStep3 hBack3
      constructor <;> omega
    · rw [hOne] at hStep3 hBack3
      constructor <;> omega
  have hBack4 := (folded_carry_transition u U 4 (by omega) hu.2.2.2.1).2
  change carry u (U-4) = (u 4 + carry u (U-1-4)) / 10 at hBack4
  have hIndex5 : U-1-4 = U-5 := by omega
  rw [hIndex5] at hBack4
  have hStep4 := next_column_overflow_interior u U 4
    (by omega) (by omega) hu.2.2.2.1 hG
  change nextColumns u U 4 + 10 * (carry u 5 + carry u (U-4+1)) =
    u 4 + u 3 + carry u 4 + carry u (U-4) at hStep4
  have hIndexPrevious3 : U-4+1 = U-3 := by omega
  rw [hOut4, hIndexPrevious3, hFourth.1, hFourth.2] at hStep4
  have hFifth :
      u 4 = 7+9*carry u (U-4) ∧ carry u 5 = carry u (U-4) := by
    have hCases : carry u (U-4) = 0 ∨ carry u (U-4) = 1 := by omega
    rcases hCases with hZero | hOne
    · rw [hZero] at hStep4 hBack4
      constructor <;> omega
    · rw [hOne] at hStep4 hBack4
      constructor <;> omega
  refine ⟨hU5, by omega, hUT, ?_⟩
  unfold GrowingTenFourSevenFiveCellProfile
  refine ⟨ha0, hb0, r, carry u (U-3), carry u (U-4), carry u (U-5),
    hr, hr3Bound, hr4Bound, hr5Bound, ?_, ?_, ?_⟩
  · simp only [hu0, hu1, hu2, hFourth.1, hFifth.1]
  · simp only [hl0, hl1, hl2, hl3, hFourth.2, hFifth.2]
  · simp only [hG, hr1, hr2]

theorem ten_four_seven_earlier_incoming_profiles
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b)
    (h3 : t 3 = 4)
    (h4 : t 4 = 9) :
    5 ≤ U ∧ 5 ≤ T ∧
    ((carry u U = 0 ∧ U = T ∧ NongrowingTenFourSevenProfile u U a b) ∨
     (carry u U = 1 ∧ U+1 = T ∧ GrowingTenFourSevenFiveCellProfile u U a b)) := by
  have hBound : carry u U ≤ 1 :=
    carry_bounded u U hu.2.2.1 U (Nat.le_refl U)
  have hCases : carry u U = 0 ∨ carry u U = 1 := by omega
  rcases hCases with hNG | hG
  · obtain ⟨hU5, hT5, hUT, hProfile⟩ :=
      nongrowing_ten_four_seven_incoming_profile
        u t U T a b hu hWidth hEdge hNG ha hb h0 h1 h2 h3 h4
    exact ⟨hU5, hT5, Or.inl ⟨hNG, hUT, hProfile⟩⟩
  · obtain ⟨hU5, hT6, hUT, hProfile⟩ :=
      growing_five_cell_profile
        u t U T a b hu hWidth hEdge hG ha hb h0 h1 h2 h3 h4
    exact ⟨hU5, by omega, Or.inr ⟨hG, hUT, hProfile⟩⟩

#print axioms ten_four_seven_earlier_incoming_profiles

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles

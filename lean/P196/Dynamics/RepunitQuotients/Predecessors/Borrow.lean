import P196.Dynamics.RepunitQuotients.Predecessors.Definitions

/-! Euclidean division exposes the actual borrow at an arbitrary decimal cut. -/

namespace PaperX07Predecessors

theorem borrow_at_cut_general (A B C D K initial : Int) (hD : 0 < D)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 1)
    (he : C + B + initial = A + D * K) :
    ∃ b : Bool, C / D + B / D + bit b = A / D + K := by
  let d := A / D + K - C / D - B / D
  have hA := Int.emod_add_ediv A D
  have hB := Int.emod_add_ediv B D
  have hC := Int.emod_add_ediv C D
  have hAn := Int.emod_nonneg A (show D ≠ 0 by omega)
  have hBn := Int.emod_nonneg B (show D ≠ 0 by omega)
  have hCn := Int.emod_nonneg C (show D ≠ 0 by omega)
  have hAb := Int.emod_lt_of_pos A hD
  have hBb := Int.emod_lt_of_pos B hD
  have hCb := Int.emod_lt_of_pos C hD
  have hd : D * d = C % D + B % D + initial - A % D := by
    dsimp only [d]
    simp only [Int.mul_sub, Int.mul_add]
    omega
  have hd0 : 0 ≤ d := by
    by_cases hn : 0 ≤ d
    · exact hn
    · have hx := Int.mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show 0 ≤ D by omega)
      simp only [Int.mul_neg, Int.mul_one] at hx
      omega
  have hd1 : d ≤ 1 := by
    by_cases hn : d ≤ 1
    · exact hn
    · have hx := Int.mul_le_mul_of_nonneg_left (show 2 ≤ d by omega) (show 0 ≤ D by omega)
      omega
  by_cases hz : d = 0
  · refine ⟨false, ?_⟩
    simp only [bit, Bool.false_eq_true, if_false]
    dsimp only [d] at hz
    omega
  · refine ⟨true, ?_⟩
    simp only [bit, if_true]
    dsimp only [d] at hd0 hd1 hz
    omega

theorem borrow_at_cut (A B C D K : Int) (hD : 0 < D)
    (he : C + B + 1 = A + D * K) :
    ∃ b : Bool, C / D + B / D + bit b = A / D + K :=
  borrow_at_cut_general A B C D K 1 hD (by decide) (by decide) he

theorem subtraction_remainder_general (A B C D K initial : Int)
    (he : C + B + initial = A + D * K) :
    C % D = (A % D - B % D - initial) % D := by
  have hc : C = (A - B - initial) + D * K := by omega
  rw [hc]
  simp [Int.add_emod, Int.sub_emod, Int.mul_emod]

theorem subtraction_remainder (A B C D K : Int)
    (he : C + B + 1 = A + D * K) :
    C % D = (A % D - B % D - 1) % D :=
  subtraction_remainder_general A B C D K 1 he

end PaperX07Predecessors

import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! Exact finite evidence already saved by candidate110's construction
refinement. The source word is not asserted to lie on the196 orbit.
The ordinary center digit9 corresponds to coefficient center18. -/
namespace Agent104.DFASafety.NativeRefinements
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem candidate110_digits :
    digits 10 69950 = [0, 5, 9, 9, 6] := by
  decide +kernel

/-- The exact dataset convention: mirror-pair sums and an ordinary center digit. -/
theorem candidate110_ordinary_fold :
    let ds := digits 10 69950
    ((pairs ds).take (ds.length / 2),
      if ds.length % 2 = 0 then none else some (ds.getD (ds.length / 2) 0)) =
      ([6, 14], some 9) := by
  decide +kernel

/-- The same center in the original coefficient-word convention. -/
theorem candidate110_coefficient_fold :
    let ds := digits 10 69950
    ((pairs ds).take (ds.length / 2),
      if ds.length % 2 = 0 then none else some ((pairs ds).getD (ds.length / 2) 0)) =
      ([6, 14], some 18) := by
  decide +kernel

theorem candidate110_edge0 : step 10 69950 = 75946 := by
  decide +kernel

theorem candidate110_edge1 : step 10 75946 = 140903 := by
  decide +kernel

theorem candidate110_edge2 : step 10 140903 = 449944 := by
  decide +kernel

theorem candidate110_final_predecessor_coefficients :
    pairs (digits 10 140903) = [4, 4, 9, 9, 4, 4] := by
  decide +kernel

theorem candidate110_terminal_palindrome : IsPal 10 449944 := by
  decide +kernel

theorem candidate110_orbit3_value : orbit 10 69950 3 = 449944 := by
  change step 10 (step 10 (step 10 69950)) = 449944
  rw [candidate110_edge0, candidate110_edge1, candidate110_edge2]

theorem candidate110_positive_palindrome_hit :
    ∃ t : Nat, 0 < t ∧ IsPal 10 (orbit 10 69950 t) := by
  refine ⟨3, by decide, ?_⟩
  rw [candidate110_orbit3_value]
  exact candidate110_terminal_palindrome

#print axioms candidate110_digits
#print axioms candidate110_ordinary_fold
#print axioms candidate110_coefficient_fold
#print axioms candidate110_edge0
#print axioms candidate110_edge1
#print axioms candidate110_edge2
#print axioms candidate110_final_predecessor_coefficients
#print axioms candidate110_terminal_palindrome
#print axioms candidate110_orbit3_value
#print axioms candidate110_positive_palindrome_hit
end Agent104.DFASafety.NativeRefinements

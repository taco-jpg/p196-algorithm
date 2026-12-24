import P196.Boundaries.Scalar240.OuterColumns.ExceptionalPrefix
import P196.Boundaries.Scalar240.OuterColumns.HeadDomains

/-!
Source-only limitation witness for the proposed one-edge phase-50 shortcut.
The source and target second-coordinate lists are explicit proposed cuts.
This statement does not assert that either source extends to an actual cap.
-/
namespace W20ScalarT240.Outer51LightLimit
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Both listed source triples satisfy the proposed head/second-coordinate
constraints and the original partial edge, while third5 survives to third13.
Thus these particular necessary conditions cannot alone exclude third5. -/
theorem phase50_pair_constraints_allow_third_five :
    ∀ Q ∈ ([[0,8,5], [0,17,5]] : List (List Nat)),
      headDigit Q ∈ headDomain 50 ∧
      Q.getD 1 0 ∈ ([8,13,17] : List Nat) ∧
      Q.getD 2 0 = 5 ∧
      partialEdgeB 50 Q [6,8,13] 0 = true ∧
      headDigit [6,8,13] ∈ headDomain 51 ∧
      ([6,8,13] : List Nat).getD 1 0 ∈ ([4,8] : List Nat) ∧
      ([6,8,13] : List Nat).getD 2 0 ≠ 9 := by
  intro Q hQ
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl <;> decide +kernel

#print axioms phase50_pair_constraints_allow_third_five
end W20ScalarT240.Outer51LightLimit

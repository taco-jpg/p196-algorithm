import P196.Actual196NongrowthAdjacency.Basic

namespace P196.Actual196NongrowthAdjacency
open P196.Agent9.InverseFibers

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def Constraints (x y : Nat) : Prop :=
  x < 19 ∧ y < 19 ∧ x % 5 ≠ 3 ∧ y % 5 ≠ 3 ∧
  (10 ≤ x → y % 5 ≠ 2) ∧ (10 ≤ y → x % 5 ≠ 2) ∧
  (x = 9 → y ≠ 2 ∧ y ≠ 7) ∧ (y = 9 → x ≠ 2 ∧ x ≠ 7)

instance (x y : Nat) : Decidable (Constraints x y) := by
  unfold Constraints
  infer_instance

theorem compatible_iff_constraints_finite : ∀ x y : Symbol,
    Compatible x.val y.val ↔ Constraints x.val y.val := by decide

theorem compatible_iff_constraints (x y : Nat) :
    Compatible x y ↔ Constraints x y := by
  by_cases hx : x < 19
  · by_cases hy : y < 19
    · exact compatible_iff_constraints_finite ⟨x,hx⟩ ⟨y,hy⟩
    · simp [Compatible, Constraints, hy]
  · simp [Compatible, Constraints, hx]

#print axioms compatible_iff_constraints
end P196.Actual196NongrowthAdjacency

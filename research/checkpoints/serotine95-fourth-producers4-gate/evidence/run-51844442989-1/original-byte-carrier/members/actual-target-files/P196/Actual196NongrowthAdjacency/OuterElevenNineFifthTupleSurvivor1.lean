import Std

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor1

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def candidates4 : List (Nat × Nat × Nat × Nat) :=
    ([
      (9, 9, 9, 14),
      (9, 9, 9, 15),
      (9, 9, 9, 16),
      (9, 9, 9, 18)
    ] : List (Nat × Nat × Nat × Nat))

private def survivor1 : List (Nat × Nat × Nat × Nat) :=
    ([(9, 9, 9, 18)] : List (Nat × Nat × Nat × Nat))

private theorem filtered_candidate1 :
    candidates4.filter (fun q => decide (17 ≤ q.2.2.2)) = survivor1 := by
  decide +kernel

theorem candidate4_filter1
    (a b c d : Nat)
    (h4 : (a, b, c, d) ∈
    ([
      (9, 9, 9, 14),
      (9, 9, 9, 15),
      (9, 9, 9, 16),
      (9, 9, 9, 18)
    ] : List (Nat × Nat × Nat × Nat)))
    (h17 : 17 ≤ d) :
    (a, b, c, d) ∈
    ([(9, 9, 9, 18)] : List (Nat × Nat × Nat × Nat)) := by
  change (a, b, c, d) ∈ survivor1
  rw [← filtered_candidate1]
  exact List.mem_filter.mpr ⟨h4, decide_eq_true_iff.mpr h17⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor1.candidate4_filter1
end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor1

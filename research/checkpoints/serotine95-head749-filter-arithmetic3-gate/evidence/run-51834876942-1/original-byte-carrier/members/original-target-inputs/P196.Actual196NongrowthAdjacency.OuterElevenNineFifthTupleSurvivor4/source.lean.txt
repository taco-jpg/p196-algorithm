import Std

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def candidates16 : List (Nat × Nat × Nat × Nat) :=
    ([
      (4, 0, 9, 10),
      (4, 0, 9, 11),
      (4, 1, 9, 9),
      (4, 1, 9, 14),
      (4, 1, 9, 15),
      (4, 1, 9, 16),
      (9, 7, 6, 9),
      (9, 8, 9, 4),
      (9, 8, 9, 5),
      (9, 8, 9, 6),
      (9, 8, 9, 9),
      (9, 8, 9, 10),
      (9, 9, 9, 14),
      (9, 9, 9, 15),
      (9, 9, 9, 16),
      (9, 9, 9, 18)
    ] : List (Nat × Nat × Nat × Nat))

private def survivors4 : List (Nat × Nat × Nat × Nat) :=
    ([
      (9, 9, 9, 14),
      (9, 9, 9, 15),
      (9, 9, 9, 16),
      (9, 9, 9, 18)
    ] : List (Nat × Nat × Nat × Nat))

private theorem filtered_candidates4 :
    candidates16.filter (fun q =>
      decide (q.1 ≠ 4 ∧ (q.1 = 9 → q.2.1 ≠ 7) ∧
        (q.1 = 9 → q.2.1 ≠ 8))) = survivors4 := by
  decide +kernel

theorem candidate16_filter4
    (a b c d : Nat)
    (h16 : (a, b, c, d) ∈
    ([
      (4, 0, 9, 10),
      (4, 0, 9, 11),
      (4, 1, 9, 9),
      (4, 1, 9, 14),
      (4, 1, 9, 15),
      (4, 1, 9, 16),
      (9, 7, 6, 9),
      (9, 8, 9, 4),
      (9, 8, 9, 5),
      (9, 8, 9, 6),
      (9, 8, 9, 9),
      (9, 8, 9, 10),
      (9, 9, 9, 14),
      (9, 9, 9, 15),
      (9, 9, 9, 16),
      (9, 9, 9, 18)
    ] : List (Nat × Nat × Nat × Nat)))
    (h4 : a ≠ 4)
    (h7 : a = 9 → b ≠ 7)
    (h8 : a = 9 → b ≠ 8) :
    (a, b, c, d) ∈
    ([
      (9, 9, 9, 14),
      (9, 9, 9, 15),
      (9, 9, 9, 16),
      (9, 9, 9, 18)
    ] : List (Nat × Nat × Nat × Nat)) := by
  change (a, b, c, d) ∈ survivors4
  rw [← filtered_candidates4]
  exact List.mem_filter.mpr ⟨h16, decide_eq_true_iff.mpr ⟨h4, h7, h8⟩⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor4.candidate16_filter4
end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor4

import Std

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor16

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
This finite implication retains the exact existing nineteen ordered tuples.
It uses an explicit first-coordinate exclusion and removes only the three
(2,9,5,...) entries. The physical SAME-history exclusion and its actual196
composition are separate proof obligations; this file supplies neither.
-/

private def candidates19 : List (Nat × Nat × Nat × Nat) :=
    ([
      (2, 9, 5, 6),
      (2, 9, 5, 9),
      (2, 9, 5, 10),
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

private def survivors16 : List (Nat × Nat × Nat × Nat) :=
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

private theorem filtered_candidates16 :
    candidates19.filter (fun q => decide (q.1 ≠ 2)) = survivors16 := by
  decide +kernel

/-- An explicit first-coordinate exclusion removes exactly three candidates. -/
theorem candidate19_filter16
    (a b c d : Nat)
    (h19 : (a, b, c, d) ∈
    ([
      (2, 9, 5, 6),
      (2, 9, 5, 9),
      (2, 9, 5, 10),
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
    (hf : a ≠ 2) :
    (a, b, c, d) ∈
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
    ] : List (Nat × Nat × Nat × Nat)) := by
  change (a, b, c, d) ∈ survivors16
  rw [← filtered_candidates16]
  exact List.mem_filter.mpr ⟨h19, decide_eq_true_iff.mpr hf⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor16.candidate19_filter16
end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor16

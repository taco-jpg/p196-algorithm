import Std

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor19

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A separate finite implication on the exact existing26 literals. The four
coordinates retain their order. Only the seven entries with initial pair
(9,6) are removed. The SAME-history physical supplier remains a separate
source/native-pending dependency; table membership is not an actual-state
premise of any downstream actual196 theorem.
-/

private def candidates26 : List (Nat × Nat × Nat × Nat) :=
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
      (9, 6, 9, 4),
      (9, 6, 9, 5),
      (9, 6, 9, 9),
      (9, 6, 9, 10),
      (9, 6, 9, 11),
      (9, 6, 9, 13),
      (9, 6, 9, 14),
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

private def survivors19 : List (Nat × Nat × Nat × Nat) :=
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

private theorem filtered_candidates19 :
    candidates26.filter (fun q => decide (q.1 = 9 → q.2.1 ≠ 6)) =
      survivors19 := by
  decide +kernel

/-- The supplied SAME-pair exclusion removes exactly the seven (9,6) entries. -/
theorem candidate26_filter19
    (a b c d : Nat)
    (h26 : (a, b, c, d) ∈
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
      (9, 6, 9, 4),
      (9, 6, 9, 5),
      (9, 6, 9, 9),
      (9, 6, 9, 10),
      (9, 6, 9, 11),
      (9, 6, 9, 13),
      (9, 6, 9, 14),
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
    (hf : a = 9 → b ≠ 6) :
    (a, b, c, d) ∈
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
    ] : List (Nat × Nat × Nat × Nat)) := by
  change (a, b, c, d) ∈ survivors19
  rw [← filtered_candidates19]
  exact List.mem_filter.mpr ⟨h26, decide_eq_true_iff.mpr hf⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor19.candidate26_filter19
end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor19

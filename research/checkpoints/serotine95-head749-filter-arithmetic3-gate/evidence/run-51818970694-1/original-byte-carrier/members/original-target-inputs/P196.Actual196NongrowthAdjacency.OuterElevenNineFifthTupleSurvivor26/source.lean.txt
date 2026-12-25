import Std

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor26

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A separate conditional filter of the exact ordered 34-tuple list from
Survivor34 source/audit pair a20234c11bcc26421adab1a6808f1c58096f0cb1.
Tuple coordinates remain (initial fourth, initial fifth, row6 fourth, row6 fifth).
The explicit new premise combines a = 2 → b = 9 with
a = 4 → b = 0 ∨ b = 1 ∨ b = 9.
It removes the two (2, 0, ...) entries plus the six (4, 3, ...) entries.
The exact survivor order is retained. Survivor32 stays a separate intermediate.
The physical supplier of this premise, actual196 entry, realizability, and
global nonexistence are outside this finite implication. Native verification
and independent source review remain pending.
-/

private def candidates34 : List (Nat × Nat × Nat × Nat) :=
    ([
      (2, 0, 9, 9),
      (2, 0, 9, 14),
      (2, 9, 5, 6),
      (2, 9, 5, 9),
      (2, 9, 5, 10),
      (4, 0, 9, 10),
      (4, 0, 9, 11),
      (4, 1, 9, 9),
      (4, 1, 9, 14),
      (4, 1, 9, 15),
      (4, 1, 9, 16),
      (4, 3, 9, 9),
      (4, 3, 9, 10),
      (4, 3, 9, 11),
      (4, 3, 9, 14),
      (4, 3, 9, 15),
      (4, 3, 9, 16),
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

private def survivors26 : List (Nat × Nat × Nat × Nat) :=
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

private theorem filtered_candidates26 :
    candidates34.filter
      (fun q => decide
        ((q.1 = 2 → q.2.1 = 9) ∧
          (q.1 = 4 → q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.1 = 9))) = survivors26 := by
  decide +kernel

/-- The supplied two implications remove exactly eight entries from the ordered 34. -/
theorem candidate34_filter26
    (a b c d : Nat)
    (h34 : (a, b, c, d) ∈
    ([
      (2, 0, 9, 9),
      (2, 0, 9, 14),
      (2, 9, 5, 6),
      (2, 9, 5, 9),
      (2, 9, 5, 10),
      (4, 0, 9, 10),
      (4, 0, 9, 11),
      (4, 1, 9, 9),
      (4, 1, 9, 14),
      (4, 1, 9, 15),
      (4, 1, 9, 16),
      (4, 3, 9, 9),
      (4, 3, 9, 10),
      (4, 3, 9, 11),
      (4, 3, 9, 14),
      (4, 3, 9, 15),
      (4, 3, 9, 16),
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
    (hf : (a = 2 → b = 9) ∧ (a = 4 → b = 0 ∨ b = 1 ∨ b = 9)) :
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
    ] : List (Nat × Nat × Nat × Nat)) := by
  change (a, b, c, d) ∈ survivors26
  rw [← filtered_candidates26]
  exact List.mem_filter.mpr
    ⟨h34, decide_eq_true_iff.mpr hf⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor26.candidate34_filter26
end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor26

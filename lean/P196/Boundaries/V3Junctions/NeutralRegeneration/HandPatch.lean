import P196.Boundaries.V3Junctions.NeutralRegeneration.RegenerationChain

/-! One hand-derived literal candidate, validated with original edges.
This supplies a realized local regeneration branch, not finite search coverage or survival evidence.
The chosen shape fails; no conclusion about the unrestricted integer orbit follows. -/
namespace V3NeutralRegeneration
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def handRows : List (List Nat) := [
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 5, 17, 6, 4, 11, 4, 5],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 16, 18, 11, 14, 13, 9, 2, 9, 10],
  [10, 9, 13, 1, 7, 6, 7, 14, 13, 6, 8, 11, 10, 6, 8, 15, 16, 11, 7, 9, 3, 12, 12, 0],
  [2, 0, 7, 3, 14, 12, 15, 9, 7, 13, 17, 3, 1, 13, 17, 11, 14, 3, 15, 18, 7, 5, 5, 1],
  [3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 12, 11, 4, 5, 12, 10, 7, 8, 9, 15, 16, 12, 10, 6],
  [7, 4, 15, 0, 17, 16, 18, 11, 15, 4, 6, 3, 9, 11, 5, 1, 15, 17, 9, 11, 14, 6, 1, 13],
  [8, 11, 10, 6, 8, 15, 16, 11, 8, 10, 10, 9, 13, 1, 7, 6, 7, 14, 8, 2, 7, 11, 7, 5],
  [17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 15, 8, 17, 4, 15, 2, 15, 10],
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 14, 16, 12, 10, 8, 8, 7],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 17, 9, 9, 14, 6, 1, 17, 16, 14]]

def handJ (i : Nat) : List Nat := handRows.getD i []
def failurePrefix : List Nat := [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 17, 9, 9, 14, 6, 1, 17, 16]

theorem hand_patch_initial :
    handJ 0 = (U 1).take 19 ++ [6, 4, 11, 4, 5] := by decide +kernel

theorem hand_patch_nine_edges : ∀ i : Fin 9,
    mwedgeOK 10 (V3JunctionClosure.edge (1 + i.val) (handJ i.val) (handJ (i.val + 1))) = true := by
  decide +kernel

/-- The first six accepted edges realize the neutral-regeneration theorem.
The required initial carry is computed from the literal source; the two
later carry-one conclusions are obtained from the original-splice theorem. -/
theorem hand_patch_regeneration :
    ∃ A1 A2 A3 A4 A5,
      handJ 1 = A1 ++ [2, 9, 10] ∧ handJ 2 = A2 ++ [12, 0] ∧
      handJ 3 = A3 ++ [5, 1] ∧ handJ 4 = A4 ++ [6] ∧ handJ 5 = A5 ++ [13] ∧
      (norm 10 A2 (mwcU 10 (B 3) (U 3))).2 = 1 ∧
      (norm 10 A4 (mwcU 10 (B 5) (U 5))).2 = 1 := by
  let A := (U 1).take 19 ++ [6, 4]
  have hstart : handJ 0 = A ++ [11, 4, 5] := by decide +kernel
  have hin : (norm 10 A (mwcU 10 (B 1) (U 1))).2 = 0 := by decide +kernel
  have hf : ∀ i : Fin 6, (handJ i.val).all (fun v => decide (v ≤ 18)) = true := by
    decide +kernel
  have hb : ∀ i, i < 6 → ∀ v ∈ handJ i, v ≤ 18 := by
    intro i hi v hv
    exact of_decide_eq_true (List.all_eq_true.mp (hf ⟨i, hi⟩) v hv)
  have hs : ∀ i, i < 6 →
      mwNextJ 10 (B (1 + i)) (U (1 + i)) (handJ i) (V (1 + i)) (C (1 + i)) =
        U (1 + i + 1) ++ (handJ (i + 1) ++ V (1 + i + 1)) := by
    intro i hi
    have he := hand_patch_nine_edges ⟨i, by omega⟩
    have h := (edge_iff_junction (1 + i) (handJ i) (handJ (i + 1)) (hb i hi)).mp he
    simpa only [rp, List.append_nil] using h
  exact neutral_branch_regenerates_thirteen 1 handJ A (by decide) hstart hin hb hs

theorem hand_patch_phase10_no_splice (K : List Nat) :
    mwNextJ 10 (B 10) (U 10) (handJ 9) (V 10) (C 10) ≠
      U 11 ++ (K ++ V 11) := by
  have hrow : handJ 9 = failurePrefix ++ [14] := rfl
  have hf : (failurePrefix ++ [14]).all (fun v => decide (v ≤ 18)) = true := by decide +kernel
  have hb : ∀ v ∈ failurePrefix ++ [14], v ≤ 18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hf v hv)
  intro h
  rw [hrow] at h
  have hc := tail_constraint 10 failurePrefix K 14 hb h
  simp [tailAllowed] at hc

#print axioms hand_patch_initial
#print axioms hand_patch_nine_edges
#print axioms hand_patch_regeneration
#print axioms hand_patch_phase10_no_splice
end V3NeutralRegeneration

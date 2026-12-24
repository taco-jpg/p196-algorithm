import P196.Boundaries.V3Junctions.BackwardCompatibility.FifteenOneBranch

/-! The unique predecessor8 source prescribed by both inlet branches, including its exact failure. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def oneBranchRows : List (List Nat) := [
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 8, 15, 6, 4, 11, 4, 5],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 16, 18, 17, 10, 13, 9, 2, 9, 10],
  [10, 9, 13, 1, 7, 6, 7, 14, 13, 6, 8, 11, 10, 6, 8, 15, 16, 17, 9, 5, 3, 12, 12, 0],
  [2, 0, 7, 3, 14, 12, 15, 9, 7, 13, 17, 3, 1, 13, 17, 11, 14, 15, 9, 11, 7, 5, 5, 1],
  [3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 12, 11, 4, 5, 12, 10, 7, 11, 6, 2, 9, 12, 10, 6],
  [7, 4, 15, 0, 17, 16, 18, 11, 15, 4, 6, 3, 9, 11, 5, 1, 16, 2, 13, 5, 9, 5, 1, 13],
  [8, 11, 10, 6, 8, 15, 16, 11, 8, 10, 10, 9, 13, 1, 7, 6, 8, 9, 6, 9, 14, 14, 6, 5],
  [17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 16, 18, 13, 9, 9, 9, 13, 10],
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 10, 16, 13, 4, 0, 0, 4, 5],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 17, 1, 14, 7, 9, 0, 0, 8, 10],
  [10, 9, 13, 1, 7, 6, 7, 14, 13, 6, 8, 11, 10, 6, 8, 16, 9, 6, 12, 16, 9, 0, 8, 9],
  [2, 0, 7, 3, 14, 12, 15, 9, 7, 13, 17, 3, 1, 13, 17, 12, 9, 14, 5, 13, 9, 1, 16, 18]]

def oneBranchJ (i : Nat) : List Nat := oneBranchRows.getD i []

theorem hand_one_branch_initial :
    oneBranchJ 0=(U 1).take 17++[8,15,6,4,11,4,5] := by decide +kernel

theorem hand_one_branch_eleven_edges : ∀ i : Fin 11,
    mwedgeOK 10 (V3JunctionClosure.edge (1+i.val) (oneBranchJ i.val) (oneBranchJ (i.val+1)))=true := by
  decide +kernel

theorem hand_one_branch_actual_carries :
    oneBranchJ 2=(oneBranchJ 2).take 19++[5,3,12,12,0] ∧
    (norm 10 ((oneBranchJ 2).take 19) (mwcU 10 (B 3) (U 3))).2=1 ∧
    oneBranchJ 4=(oneBranchJ 4).take 20++[9,12,10,6] ∧
    (norm 10 ((oneBranchJ 4).take 20) (mwcU 10 (B 5) (U 5))).2=0 ∧
    oneBranchJ 6=(oneBranchJ 6).take 21++[14,6,5] ∧
    (norm 10 ((oneBranchJ 6).take 21) (mwcU 10 (B 7) (U 7))).2=1 ∧
    (oneBranchJ 10).getLast?=some 9 ∧ (oneBranchJ 11).getLast?=some 18 := by decide +kernel

theorem hand_one_branch_phase12_no_splice (K : List Nat) :
    mwNextJ 10 (B 12) (U 12) (oneBranchJ 11) (V 12) (C 12) ≠
      U 13 ++ (K ++ V 13) := by
  let A := (oneBranchJ 11).take 23
  have hlast : oneBranchJ 11=A++[18] := by decide +kernel
  have hf : (oneBranchJ 11).all (fun v => decide (v≤18))=true := by decide +kernel
  have hb : ∀ v∈A++[18], v≤18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hf v (by simpa only [hlast] using hv))
  intro h
  rw [hlast] at h
  have ht := tail_constraint 12 A K 18 hb h
  simp [tailAllowed] at ht

#print axioms hand_one_branch_initial
#print axioms hand_one_branch_eleven_edges
#print axioms hand_one_branch_actual_carries
#print axioms hand_one_branch_phase12_no_splice
end V3BackwardCompatibility

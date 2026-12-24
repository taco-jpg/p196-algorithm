import P196.Boundaries.V3Junctions.JunctionTail.OddSplice

/-! One specified hand repair of the preceding private candidate.
This records a failed original-splice format, not search coverage or a claim
about the later unrestricted decimal orbit. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def repairRows : List (List Nat) := [
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 5, 13, 6, 4, 11, 4, 5],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 16, 18, 11, 6, 13, 9, 2, 9, 10],
  [10, 9, 13, 1, 7, 6, 7, 14, 13, 6, 8, 11, 10, 6, 8, 15, 16, 11, 8, 10, 3, 12, 12, 0],
  [2, 0, 7, 3, 14, 12, 15, 9, 7, 13, 17, 3, 1, 13, 17, 11, 14, 3, 18, 0, 8, 5, 5, 1],
  [3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 12, 11, 4, 5, 12, 10, 7, 8, 12, 9, 8, 13, 10, 6],
  [7, 4, 15, 0, 17, 16, 18, 11, 15, 4, 6, 3, 9, 11, 5, 1, 15, 17, 4, 9, 18, 7, 1, 13],
  [8, 11, 10, 6, 8, 15, 16, 11, 8, 10, 10, 9, 13, 1, 7, 6, 7, 14, 12, 14, 8, 16, 8, 5],
  [17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 15, 9, 6, 9, 18, 12, 17, 10],
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 5, 16, 16, 8, 12, 11, 9]]

def repairJ (i : Nat) : List Nat := repairRows.getD i []

theorem hand_repair_initial :
    repairJ 0 = (U 1).take 18 ++ [13, 6, 4, 11, 4, 5] := by decide +kernel

theorem hand_repair_eight_edges : ∀ i : Fin 8,
    mwedgeOK 10 (V3JunctionClosure.edge (1 + i.val) (repairJ i.val) (repairJ (i.val + 1))) = true := by
  decide +kernel

theorem hand_repair_phase9_no_splice (K : List Nat) :
    mwNextJ 10 (B 9) (U 9) (repairJ 8) (V 9) (C 9) ≠
      U 10 ++ (K ++ V 10) := by
  have hf : (repairJ 8).all (fun v => decide (v ≤ 18)) = true := by decide +kernel
  have hb : ∀ v ∈ repairJ 8, v ≤ 18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hf v hv)
  have hc : mweJ 10 (B 9) (U 9) (repairJ 8) = 1 := by decide +kernel
  intro h
  have hz := ((odd_splice_iff 9 (repairJ 8) K (by decide) hb).mp h).2.1
  rw [hc] at hz
  contradiction

#print axioms hand_repair_initial
#print axioms hand_repair_eight_edges
#print axioms hand_repair_phase9_no_splice
end V3BackwardCompatibility

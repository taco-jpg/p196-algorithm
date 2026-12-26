import P196.Boundaries.V3Junctions.BackwardCompatibility.FixedBeforeFifteenZero

/-! The single source forced by the fixed-prefix inlet0 branch, with exact failure. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def twoCoupledRows : List (List Nat) := [
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 3, 15, 6, 4, 11, 4, 5],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 16, 18, 7, 10, 13, 9, 2, 9, 10],
  [10, 9, 13, 1, 7, 6, 7, 14, 13, 6, 8, 11, 10, 6, 8, 15, 16, 16, 8, 5, 3, 12, 12, 0],
  [2, 0, 7, 3, 14, 12, 15, 9, 7, 13, 17, 3, 1, 13, 17, 11, 14, 13, 17, 10, 7, 5, 5, 1],
  [3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 12, 11, 4, 5, 12, 10, 7, 9, 12, 9, 8, 12, 10, 6],
  [7, 4, 15, 0, 17, 16, 18, 11, 15, 4, 6, 3, 9, 11, 5, 1, 16, 9, 4, 9, 18, 5, 1, 13],
  [8, 11, 10, 6, 8, 15, 16, 11, 8, 10, 10, 9, 13, 1, 7, 6, 8, 6, 14, 14, 8, 14, 6, 5],
  [17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 16, 13, 9, 9, 18, 8, 13, 10],
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 10, 11, 4, 0, 9, 17, 12, 5],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 17, 1, 3, 9, 1, 9, 15, 5, 11]]

def twoCoupledJ (i : Nat) : List Nat := twoCoupledRows.getD i []

theorem hand_two_coupled_initial :
    twoCoupledJ 0=(U 1).take 17++[3,15,6,4,11,4,5] := by decide +kernel

theorem hand_two_coupled_nine_edges : ∀ i : Fin 9,
    mwedgeOK 10 (V3JunctionClosure.edge (1+i.val) (twoCoupledJ i.val) (twoCoupledJ (i.val+1)))=true := by
  decide +kernel

theorem hand_two_coupled_actual_carries :
    twoCoupledJ 2=(twoCoupledJ 2).take 19++[5,3,12,12,0] ∧
    (norm 10 ((twoCoupledJ 2).take 19) (mwcU 10 (B 3) (U 3))).2=0 ∧
    twoCoupledJ 4=(twoCoupledJ 4).take 20++[8,12,10,6] ∧
    (norm 10 ((twoCoupledJ 4).take 20) (mwcU 10 (B 5) (U 5))).2=1 ∧
    twoCoupledJ 6=(twoCoupledJ 6).take 21++[14,6,5] ∧
    (norm 10 ((twoCoupledJ 6).take 21) (mwcU 10 (B 7) (U 7))).2=0 ∧
    (twoCoupledJ 8).getLast?=some 5 ∧
    (norm 10 ((twoCoupledJ 8).take 23) (mwcU 10 (B 9) (U 9))).2=1 := by decide +kernel

theorem hand_two_coupled_phase10_no_splice (K : List Nat) :
    mwNextJ 10 (B 10) (U 10) (twoCoupledJ 9) (V 10) (C 10) ≠
      U 11 ++ (K ++ V 11) := by
  let A := (twoCoupledJ 9).take 23
  have hlast : twoCoupledJ 9=A++[11] := by decide +kernel
  have hf : (twoCoupledJ 9).all (fun v => decide (v≤18))=true := by decide +kernel
  have hb : ∀ v∈A++[11], v≤18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hf v (by simpa only [hlast] using hv))
  intro h
  rw [hlast] at h
  have ht := tail_constraint 10 A K 11 hb h
  simp [tailAllowed] at ht

#print axioms hand_two_coupled_initial
#print axioms hand_two_coupled_nine_edges
#print axioms hand_two_coupled_actual_carries
#print axioms hand_two_coupled_phase10_no_splice
end V3BackwardCompatibility

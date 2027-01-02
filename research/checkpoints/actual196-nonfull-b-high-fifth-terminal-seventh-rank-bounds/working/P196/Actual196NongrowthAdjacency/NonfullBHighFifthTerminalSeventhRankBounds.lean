import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Complete original seven-column rank-zero certificates for the corrected
high-fifth terminal family. No capped inverse frontier enters this file.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def rankTree : RankTree :=
  (.node 957025873 [1,6,9,11,9,3,15] 0
  (.node 957025855 [1,6,9,11,9,2,16] 0
    (.node 957025852 [1,6,9,11,9,2,13] 0
      (.node 957025851 [1,6,9,11,9,2,12] 0
        (.node 957025850 [1,6,9,11,9,2,11] 0
          .empty
          .empty)
        .empty)
      (.node 957025854 [1,6,9,11,9,2,15] 0
        (.node 957025853 [1,6,9,11,9,2,14] 0
          .empty
          .empty)
        .empty))
    (.node 957025870 [1,6,9,11,9,3,12] 0
      (.node 957025857 [1,6,9,11,9,2,18] 0
        (.node 957025856 [1,6,9,11,9,2,17] 0
          .empty
          .empty)
        .empty)
      (.node 957025872 [1,6,9,11,9,3,14] 0
        (.node 957025871 [1,6,9,11,9,3,13] 0
          .empty
          .empty)
        .empty)))
  (.node 957025973 [1,6,9,11,9,9,1] 0
    (.node 957025876 [1,6,9,11,9,3,18] 0
      (.node 957025875 [1,6,9,11,9,3,17] 0
        (.node 957025874 [1,6,9,11,9,3,16] 0
          .empty
          .empty)
        .empty)
      (.node 957025972 [1,6,9,11,9,9,0] 0
        (.node 957025877 [1,6,9,11,9,4,0] 0
          .empty
          .empty)
        .empty))
    (.node 957025976 [1,6,9,11,9,9,4] 0
      (.node 957025975 [1,6,9,11,9,9,3] 0
        (.node 957025974 [1,6,9,11,9,9,2] 0
          .empty
          .empty)
        .empty)
      (.node 957025977 [1,6,9,11,9,9,5] 0
        .empty
        .empty))))

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 7) := by
  unfold CheckedRows
  decide

private theorem two_large_seventh_paths_bound_initials :
    ([11,12,13,14,15,16,17,18] : List Nat).all
      (fun a => checkInitial rankTree 0 [1,6,9,11,9,2,a]) = true := by
  decide

theorem two_large_seventh_paths_bound
    (n a : Nat) (q : List Nat)
    (range : 11≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,2,a] q) : n≤0 := by
  have member : a ∈ ([11,12,13,14,15,16,17,18] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp two_large_seventh_paths_bound_initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

private theorem three_large_seventh_paths_bound_initials :
    ([12,13,14,15,16,17,18] : List Nat).all
      (fun a => checkInitial rankTree 0 [1,6,9,11,9,3,a]) = true := by
  decide

theorem three_large_seventh_paths_bound
    (n a : Nat) (q : List Nat)
    (range : 12≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,3,a] q) : n≤0 := by
  have member : a ∈ ([12,13,14,15,16,17,18] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp three_large_seventh_paths_bound_initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

private theorem four_zero_seventh_paths_bound_initial :
    checkInitial rankTree 0 [1,6,9,11,9,4,0] = true := by
  decide

theorem four_zero_seventh_paths_bound
    (n : Nat) (q : List Nat)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,4,0] q) : n≤0 := by
  have selected := four_zero_seventh_paths_bound_initial
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

private theorem nine_small_seventh_paths_bound_initials :
    ([0,1,2,3,4,5] : List Nat).all
      (fun a => checkInitial rankTree 0 [1,6,9,11,9,9,a]) = true := by
  decide

theorem nine_small_seventh_paths_bound
    (n a : Nat) (q : List Nat)
    (small : a≤5)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,9,a] q) : n≤0 := by
  have member : a ∈ ([0,1,2,3,4,5] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp nine_small_seventh_paths_bound_initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.two_large_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.three_large_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.four_zero_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.nine_small_seventh_paths_bound

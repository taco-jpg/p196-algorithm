import P196.Agent104P620Witness.FastRowsBase

/-! SOURCE_ONLY_UNCOMPILED. Only the four complete inverse closures are used. -/
namespace P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  (.node 26531714913 [10,12,18,2,7,15,3,1] 2
  (.node 21757639157 [5,6,9,1,3,17,11,0] 1
    (.node 19392889410 [2,13,4,0,11,18,5,0] 0
      .empty
      .empty)
    (.node 26531714912 [10,12,18,2,7,15,3,0] 0
      .empty
      .empty))
  (.node 26531714950 [10,12,18,2,7,15,5,0] 0
    (.node 26531714914 [10,12,18,2,7,15,3,2] 2
      .empty
      .empty)
    .empty))

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 8) := by
  unfold CheckedRows
  decide

private theorem third_small_initials :
    ([0,1,2] : List Nat).all
      (fun a => checkInitial rankTree 2 [10,12,18,2,7,15,3,a]) = true := by decide

private theorem fifth_zero_initial :
    checkInitial rankTree 0 [10,12,18,2,7,15,5,0] = true := by decide

theorem third_small_eighth_paths_bound
    (n a : Nat) (q : List Nat) (small : a≤2)
    (path : BackPath (LongEdge 8) n [10,12,18,2,7,15,3,a] q) : n≤2 := by
  have member : a ∈ ([0,1,2] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp third_small_initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

theorem fifth_zero_eighth_paths_bound
    (n : Nat) (q : List Nat)
    (path : BackPath (LongEdge 8) n [10,12,18,2,7,15,5,0] q) : n≤0 := by
  exact checked_long_path_bound
    (checkedRows_fast_to_long all_rows_checked) path fifth_zero_initial

end P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds

#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.third_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.fifth_zero_eighth_paths_bound

import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Complete rank-zero certificates for thirty-two exact eighth-column prefixes.
The other forty-four capped diagnostic prefixes are not included.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def rankTree : RankTree :=
  (.node 18183491683 [1,6,9,11,9,4,1,1] 0
  (.node 18183491473 [1,6,9,11,9,3,9,0] 0
    (.node 18183491116 [1,6,9,11,9,2,9,4] 0
      (.node 18183491114 [1,6,9,11,9,2,9,2] 0
        (.node 18183491113 [1,6,9,11,9,2,9,1] 0
          (.node 18183491112 [1,6,9,11,9,2,9,0] 0
            .empty
            .empty)
          .empty)
        (.node 18183491115 [1,6,9,11,9,2,9,3] 0
          .empty
          .empty))
      (.node 18183491118 [1,6,9,11,9,2,9,6] 0
        (.node 18183491117 [1,6,9,11,9,2,9,5] 0
          .empty
          .empty)
        (.node 18183491119 [1,6,9,11,9,2,9,7] 0
          .empty
          .empty)))
    (.node 18183491477 [1,6,9,11,9,3,9,4] 0
      (.node 18183491475 [1,6,9,11,9,3,9,2] 0
        (.node 18183491474 [1,6,9,11,9,3,9,1] 0
          .empty
          .empty)
        (.node 18183491476 [1,6,9,11,9,3,9,3] 0
          .empty
          .empty))
      (.node 18183491479 [1,6,9,11,9,3,9,6] 0
        (.node 18183491478 [1,6,9,11,9,3,9,5] 0
          .empty
          .empty)
        (.node 18183491682 [1,6,9,11,9,4,1,0] 0
          .empty
          .empty))))
  (.node 18183491712 [1,6,9,11,9,4,2,11] 0
    (.node 18183491687 [1,6,9,11,9,4,1,5] 0
      (.node 18183491685 [1,6,9,11,9,4,1,3] 0
        (.node 18183491684 [1,6,9,11,9,4,1,2] 0
          .empty
          .empty)
        (.node 18183491686 [1,6,9,11,9,4,1,4] 0
          .empty
          .empty))
      (.node 18183491689 [1,6,9,11,9,4,1,7] 0
        (.node 18183491688 [1,6,9,11,9,4,1,6] 0
          .empty
          .empty)
        (.node 18183491690 [1,6,9,11,9,4,1,8] 0
          .empty
          .empty)))
    (.node 18183491716 [1,6,9,11,9,4,2,15] 0
      (.node 18183491714 [1,6,9,11,9,4,2,13] 0
        (.node 18183491713 [1,6,9,11,9,4,2,12] 0
          .empty
          .empty)
        (.node 18183491715 [1,6,9,11,9,4,2,14] 0
          .empty
          .empty))
      (.node 18183491718 [1,6,9,11,9,4,2,17] 0
        (.node 18183491717 [1,6,9,11,9,4,2,16] 0
          .empty
          .empty)
        (.node 18183491719 [1,6,9,11,9,4,2,18] 0
          .empty
          .empty)))))

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 8) := by
  unfold CheckedRows
  decide

private theorem two_nine_small_eighth_paths_bound_initials :
    ([0,1,2,3,4,5,6,7] : List Nat).all
      (fun b => checkInitial rankTree 0 [1,6,9,11,9,2,9,b]) = true := by
  decide

theorem two_nine_small_eighth_paths_bound
    (n b : Nat) (q : List Nat)
    (small : b≤7)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,2,9,b] q) : n≤0 := by
  have member : b ∈ ([0,1,2,3,4,5,6,7] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp two_nine_small_eighth_paths_bound_initials b member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

private theorem three_nine_small_eighth_paths_bound_initials :
    ([0,1,2,3,4,5,6] : List Nat).all
      (fun b => checkInitial rankTree 0 [1,6,9,11,9,3,9,b]) = true := by
  decide

theorem three_nine_small_eighth_paths_bound
    (n b : Nat) (q : List Nat)
    (small : b≤6)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,3,9,b] q) : n≤0 := by
  have member : b ∈ ([0,1,2,3,4,5,6] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp three_nine_small_eighth_paths_bound_initials b member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

private theorem four_one_small_eighth_paths_bound_initials :
    ([0,1,2,3,4,5,6,7,8] : List Nat).all
      (fun b => checkInitial rankTree 0 [1,6,9,11,9,4,1,b]) = true := by
  decide

theorem four_one_small_eighth_paths_bound
    (n b : Nat) (q : List Nat)
    (small : b≤8)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,4,1,b] q) : n≤0 := by
  have member : b ∈ ([0,1,2,3,4,5,6,7,8] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp four_one_small_eighth_paths_bound_initials b member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

private theorem four_two_large_eighth_paths_bound_initials :
    ([11,12,13,14,15,16,17,18] : List Nat).all
      (fun b => checkInitial rankTree 0 [1,6,9,11,9,4,2,b]) = true := by
  decide

theorem four_two_large_eighth_paths_bound
    (n b : Nat) (q : List Nat)
    (range : 11≤b ∧ b≤18)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,4,2,b] q) : n≤0 := by
  have member : b ∈ ([11,12,13,14,15,16,17,18] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp four_two_large_eighth_paths_bound_initials b member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.two_nine_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.three_nine_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_one_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_two_large_eighth_paths_bound

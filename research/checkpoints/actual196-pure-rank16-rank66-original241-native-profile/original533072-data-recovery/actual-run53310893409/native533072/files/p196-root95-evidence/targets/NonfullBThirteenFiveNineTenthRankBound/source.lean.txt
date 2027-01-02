import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Complete original ten-column inverse certificate for the newly selected
same-row Q prefix. All16 rows are checked against fastLongPred10.
The generator and its supplied edges are not trusted by the Lean proof.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound

open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  (.node 6568675842376 [1,6,14,10,14,9,1,0,13,13] 0
    (.node 6564241149067 [1,6,9,11,9,9,1,0,13,13] 0
      (.node 6564240501062 [1,6,9,11,9,4,1,10,13,3] 0
        (.node 6564240501039 [1,6,9,11,9,4,1,10,11,18] 0
          (.node 6564228188968 [1,6,9,11,4,4,11,10,3,4] 0
            .empty
            .empty)
          .empty)
        (.node 6564241149043 [1,6,9,11,9,9,1,0,12,8] 0
          .empty
          .empty))
      (.node 6568675194371 [1,6,14,10,14,4,1,10,13,3] 0
        (.node 6568675194348 [1,6,14,10,14,4,1,10,11,18] 0
          .empty
          .empty)
        (.node 6568675842352 [1,6,14,10,14,9,1,0,12,8] 0
          .empty
          .empty)))
    (.node 7854733157716 [5,6,9,5,18,18,6,2,14,16] 2
      (.node 7005390389164 [2,13,9,2,9,9,3,1,7,8] 1
        (.node 7005390389117 [2,13,9,2,9,9,3,1,4,18] 1
          .empty
          .empty)
        (.node 7854733157622 [5,6,9,5,18,18,6,2,9,17] 2
          .empty
          .empty))
      (.node 9578397588373 [10,12,18,11,17,17,13,5,9,14] 3
        (.node 7854733157717 [5,6,9,5,18,18,6,2,14,17] 2
          .empty
          .empty)
        (.node 9578397588374 [10,12,18,11,17,17,13,5,9,15] 3
          .empty
          .empty))))

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 10) := by
  unfold CheckedRows
  decide

private theorem initials :
    ([14,15] : List Nat).all (fun c =>
      checkInitial rankTree 3 [10,12,18,11,17,17,13,5,9,c]) = true := by
  decide

theorem thirteen_five_nine_tenth_paths_bound
    (n c : Nat) (q : List Nat)
    (choice : c=14 ∨ c=15)
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,5,9,c] q) : n≤3 := by
  have member : c ∈ ([14,15] : List Nat) := by simpa using choice
  have selected := List.all_eq_true.mp initials c member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound.thirteen_five_nine_tenth_paths_bound

end P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound

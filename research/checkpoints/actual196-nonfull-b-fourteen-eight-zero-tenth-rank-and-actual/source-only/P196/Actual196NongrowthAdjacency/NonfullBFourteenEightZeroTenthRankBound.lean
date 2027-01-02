import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
The six Q7eight/Q8zero rows have empty original predecessor sets.
These rows are extracted from the single capped q14/V8ten exploration;
the other nine roots and their frontier remain unresolved.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  (.node 9578397596141 [10,12,18,11,17,17,14,8,0,11] 0
    (.node 9578397596133 [10,12,18,11,17,17,14,8,0,3] 0
      (.node 9578397596132 [10,12,18,11,17,17,14,8,0,2] 0
        .empty
        .empty)
      (.node 9578397596134 [10,12,18,11,17,17,14,8,0,4] 0
        .empty
        .empty))
    (.node 9578397596143 [10,12,18,11,17,17,14,8,0,13] 0
      (.node 9578397596142 [10,12,18,11,17,17,14,8,0,12] 0
        .empty
        .empty)
      .empty))

private def initialWords : List Word :=
  [
    [10,12,18,11,17,17,14,8,0,2],
    [10,12,18,11,17,17,14,8,0,3],
    [10,12,18,11,17,17,14,8,0,4],
    [10,12,18,11,17,17,14,8,0,11],
    [10,12,18,11,17,17,14,8,0,12],
    [10,12,18,11,17,17,14,8,0,13]]

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 10) := by
  unfold CheckedRows
  decide

private theorem initials :
    initialWords.all (checkInitial rankTree 0) = true := by
  decide

theorem fourteen_eight_zero_tenth_paths_bound
    (n c : Nat) (q : List Nat)
    (choice : (c=2 ∨ c=3 ∨ c=4 ∨ c=11 ∨ c=12 ∨ c=13))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,14,8,0,c] q) : n≤0 := by
  have member : [10,12,18,11,17,17,14,8,0,c] ∈ initialWords := by
    rcases choice with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have selected := List.all_eq_true.mp initials
    [10,12,18,11,17,17,14,8,0,c] member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

#print axioms P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound.fourteen_eight_zero_tenth_paths_bound

end P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound

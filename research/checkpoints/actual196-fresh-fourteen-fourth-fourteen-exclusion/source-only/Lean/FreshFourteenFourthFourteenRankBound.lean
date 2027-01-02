import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Fifteen complete original four-column inverse rows exclude a fourth14
in the retained [14,3,2] and [14,3,11] source profiles.
The first eleven rows are reused without any repeated inverse census;
four added rows attach the actual source profiles to that closed graph.
Every row is checked against the original fastLongPred 4 relation.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound

open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def rankTree : RankTree :=
  (.node 154838 [3,10,17,7] 4
    (.node 142750 [1,15,8,3] 0
      (.node 141135 [1,10,18,3] 0
        (.node 141112 [1,10,16,18] 0
          .empty
          .empty)
        (.node 142729 [1,15,7,1] 0
          .empty
          .empty))
      (.node 151590 [3,1,17,8] 1
        (.node 151543 [3,1,14,18] 1
          .empty
          .empty)
        (.node 154795 [3,10,15,2] 1
          .empty
          .empty)))
    (.node 178996 [7,1,15,16] 5
      (.node 172842 [6,3,14,18] 2
        (.node 172747 [6,3,9,18] 2
          .empty
          .empty)
        (.node 178910 [7,1,11,6] 2
          .empty
          .empty))
      (.node 227482 [14,3,2,14] 3
        (.node 215344 [12,7,9,17] 3
          .empty
          .empty)
        (.node 227653 [14,3,11,14] 6
          .empty
          .empty))))

theorem all_rows_checked : CheckedRows rankTree (fastLongPred 4) := by
  unfold CheckedRows
  decide

theorem initials :
    ([2,11] : List Nat).all (fun c =>
      checkInitial rankTree 6 [14,3,c,14]) = true := by
  decide

theorem fourth_fourteen_paths_bound
    (n c : Nat) (q : List Nat)
    (choice : c=2 ∨ c=11)
    (path : BackPath (LongEdge 4) n [14,3,c,14] q) : n≤6 := by
  have member : c ∈ ([2,11] : List Nat) := by simpa using choice
  have selected := List.all_eq_true.mp initials c member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.all_rows_checked
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.initials
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.fourth_fourteen_paths_bound

end P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound

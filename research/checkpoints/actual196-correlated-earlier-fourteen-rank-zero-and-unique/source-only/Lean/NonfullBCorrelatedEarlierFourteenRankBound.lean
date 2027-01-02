import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Two exact earlier rows of the selected fourteen-column trace have no
original predecessor. Both complete rows already occur in the saved
85ad32 original-inverse graph. This file makes no additional enumeration.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  .node 855458386524020229 [1,6,9,11,9,4,1,14,11,17,9,4,17,9] 0
    (.node 855458386289933190 [1,6,9,11,9,4,1,9,12,7,4,15,7,0] 0 .empty .empty)
    .empty

private def initialWords : List Word := [[1,6,9,11,9,4,1,9,12,7,4,15,7,0],[1,6,9,11,9,4,1,14,11,17,9,4,17,9]]

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 14) := by
  unfold CheckedRows
  decide

private theorem initials :
    initialWords.all (checkInitial rankTree 0) = true := by
  decide

theorem correlated_earlier_fourteen_paths_bound
    (n : Nat) (p q : Word)
    (choice : p=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∨ p=[1,6,9,11,9,4,1,14,11,17,9,4,17,9])
    (path : BackPath (LongEdge 14) n p q) : n≤0 := by
  have member : p ∈ initialWords := by
    rcases choice with rfl | rfl <;> decide
  have selected := List.all_eq_true.mp initials p member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

#print axioms P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound

end P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound

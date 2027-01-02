import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
All six seventh-column alternatives supplied by the same b1/j0/k0 earlier
history have complete original inverse rank at most three.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBSecondLowCarryInverseRankBound

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  (.node 1145171554 [5,6,9,5,18,7,1] 2
  (.node 957672376 [1,6,14,10,14,1,5] 0
    (.node 957025825 [1,6,9,11,9,1,5] 0
      (.node 957024031 [1,6,9,11,4,1,16] 0
        (.node 957024030 [1,6,9,11,4,1,15] 0
          .empty
          .empty)
        .empty)
      (.node 957025826 [1,6,9,11,9,1,6] 0
        .empty
        .empty))
    (.node 1021342712 [2,13,9,2,9,3,11] 1
      (.node 1021342711 [2,13,9,2,9,3,10] 1
        (.node 957672377 [1,6,14,10,14,1,6] 0
          .empty
          .empty)
        .empty)
      (.node 1021342714 [2,13,9,2,9,3,13] 1
        .empty
        .empty)))
  (.node 1396471029 [10,12,18,11,16,15,4] 3
    (.node 1145171560 [5,6,9,5,18,7,7] 2
      (.node 1145171559 [5,6,9,5,18,7,6] 2
        (.node 1145171555 [5,6,9,5,18,7,2] 2
          .empty
          .empty)
        .empty)
      (.node 1396471028 [10,12,18,11,16,15,3] 3
        .empty
        .empty))
    (.node 1396471038 [10,12,18,11,16,15,13] 3
      (.node 1396471037 [10,12,18,11,16,15,12] 3
        (.node 1396471030 [10,12,18,11,16,15,5] 3
          .empty
          .empty)
        .empty)
      (.node 1396471039 [10,12,18,11,16,15,14] 3
        .empty
        .empty))))

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 7) := by
  unfold CheckedRows
  decide

private theorem initials :
    ([3,4,5,12,13,14] : List Nat).all
      (fun a => checkInitial rankTree 3 [10,12,18,11,16,15,a]) = true := by
  decide

theorem second_low_carry_seventh_paths_bound
    (n a : Nat) (q : List Nat)
    (choice : a=3 ∨ a=4 ∨ a=5 ∨ a=12 ∨ a=13 ∨ a=14)
    (path : BackPath (LongEdge 7) n [10,12,18,11,16,15,a] q) : n≤3 := by
  have member : a ∈ ([3,4,5,12,13,14] : List Nat) := by simpa using choice
  have selected := List.all_eq_true.mp initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

end P196.Actual196NongrowthAdjacency.NonfullBSecondLowCarryInverseRankBound

#print axioms P196.Actual196NongrowthAdjacency.NonfullBSecondLowCarryInverseRankBound.second_low_carry_seventh_paths_bound

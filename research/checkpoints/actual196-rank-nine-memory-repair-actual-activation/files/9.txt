import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Complementary complete inverse restrictions for the SAME earlier source
selected by NonfullB large fifth-branch history. Only complete closures are
included. The other sixth coefficients are not excluded by this certificate.
The actual196 attachment must retain the required four genuine long edges.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds

open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  (.node 73495056 [10,12,18,2,7,16] 2
  (.node 53754878 [2,13,9,2,9,2] 1
    (.node 50403808 [1,6,14,10,14,0] 0
      (.node 50369685 [1,6,9,11,4,1] 0
        (.node 50369684 [1,6,9,11,4,0] 0
          .empty
          .empty)
        (.node 50369779 [1,6,9,11,9,0] 0
          .empty
          .empty))
      (.node 53754876 [2,13,9,2,9,0] 1
        (.node 53719915 [2,13,4,0,11,18] 0
          .empty
          .empty)
        (.node 53754877 [2,13,9,2,9,1] 1
          .empty
          .empty)))
    (.node 60272182 [5,6,9,5,18,2] 2
      (.node 60272180 [5,6,9,5,18,0] 2
        (.node 60270469 [5,6,9,1,3,18] 1
          .empty
          .empty)
        (.node 60272181 [5,6,9,5,18,1] 2
          .empty
          .empty))
      (.node 60272184 [5,6,9,5,18,4] 2
        (.node 60272183 [5,6,9,5,18,3] 2
          .empty
          .empty)
        (.node 60272185 [5,6,9,5,18,5] 2
          .empty
          .empty))))
  (.node 73498465 [10,12,18,11,16,5] 3
    (.node 73498461 [10,12,18,11,16,1] 3
      (.node 73495058 [10,12,18,2,7,18] 0
        (.node 73495057 [10,12,18,2,7,17] 2
          .empty
          .empty)
        (.node 73498460 [10,12,18,11,16,0] 0
          .empty
          .empty))
      (.node 73498463 [10,12,18,11,16,3] 3
        (.node 73498462 [10,12,18,11,16,2] 3
          .empty
          .empty)
        (.node 73498464 [10,12,18,11,16,4] 3
          .empty
          .empty)))
    (.node 73498470 [10,12,18,11,16,10] 3
      (.node 73498467 [10,12,18,11,16,7] 3
        (.node 73498466 [10,12,18,11,16,6] 3
          .empty
          .empty)
        (.node 73498468 [10,12,18,11,16,8] 3
          .empty
          .empty))
      (.node 73498472 [10,12,18,11,16,12] 3
        (.node 73498471 [10,12,18,11,16,11] 3
          .empty
          .empty)
        .empty))))

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 6) := by
  unfold CheckedRows
  decide

private theorem two_seven_initials :
    ([16,17,18] : List Nat).all (fun a =>
      checkInitial rankTree 2 [10,12,18,2,7,a]) = true := by
  decide

private theorem eleven_sixteen_initials :
    ([0,1,2,3,4,5,6,7,8,10,11,12] : List Nat).all (fun a =>
      checkInitial rankTree 3 [10,12,18,11,16,a]) = true := by
  decide

theorem two_seven_large_sixth_paths_bound
    (n a : Nat) (q : List Nat)
    (choice : a=16 ∨ a=17 ∨ a=18)
    (path : BackPath (LongEdge 6) n [10,12,18,2,7,a] q) : n≤2 := by
  have member : a ∈ ([16,17,18] : List Nat) := by simpa using choice
  have selected := List.all_eq_true.mp two_seven_initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

theorem eleven_sixteen_small_sixth_paths_bound
    (n a : Nat) (q : List Nat)
    (choice : a≤8 ∨ a=10 ∨ a=11 ∨ a=12)
    (path : BackPath (LongEdge 6) n [10,12,18,11,16,a] q) : n≤3 := by
  have member : a ∈ ([0,1,2,3,4,5,6,7,8,10,11,12] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp eleven_sixteen_initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

end P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds

#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound

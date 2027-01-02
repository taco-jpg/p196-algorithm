import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Complete original ten-column inverse certificate for the remaining
q13/V7three/f8seven same-row Q families. All63 rows are checked against
the entire original fastLongPred10; supplied generator edges are untrusted.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound

open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  (.node 6568675842351 [1,6,14,10,14,9,1,0,12,7] 0
    (.node 6564240501492 [1,6,9,11,9,4,1,11,16,15] 0
      (.node 6564228189398 [1,6,9,11,4,4,11,11,6,16] 0
        (.node 6564228189350 [1,6,9,11,4,4,11,11,4,6] 0
          (.node 6564228188966 [1,6,9,11,4,4,11,10,3,2] 0
            (.node 6564228188943 [1,6,9,11,4,4,11,10,1,17] 0
              .empty
              .empty)
            (.node 6564228189349 [1,6,9,11,4,4,11,11,4,5] 0
              .empty
              .empty))
          (.node 6564228189396 [1,6,9,11,4,4,11,11,6,14] 0
            (.node 6564228189391 [1,6,9,11,4,4,11,11,6,9] 0
              .empty
              .empty)
            (.node 6564228189397 [1,6,9,11,4,4,11,11,6,15] 0
              .empty
              .empty)))
        (.node 6564240501061 [1,6,9,11,9,4,1,10,13,2] 0
          (.node 6564228189444 [1,6,9,11,4,4,11,11,9,5] 0
            (.node 6564228189443 [1,6,9,11,4,4,11,11,9,4] 0
              .empty
              .empty)
            (.node 6564240501038 [1,6,9,11,9,4,1,10,11,17] 0
              .empty
              .empty))
          (.node 6564240501444 [1,6,9,11,9,4,1,11,14,5] 0
            (.node 6564240501443 [1,6,9,11,9,4,1,11,14,4] 0
              .empty
              .empty)
            (.node 6564240501491 [1,6,9,11,9,4,1,11,16,14] 0
              .empty
              .empty))))
      (.node 6564241149496 [1,6,9,11,9,9,1,1,17,5] 0
        (.node 6564241149355 [1,6,9,11,9,9,1,1,9,16] 0
          (.node 6564241149066 [1,6,9,11,9,9,1,0,13,12] 0
            (.node 6564241149042 [1,6,9,11,9,9,1,0,12,7] 0
              .empty
              .empty)
            (.node 6564241149354 [1,6,9,11,9,9,1,1,9,15] 0
              .empty
              .empty))
          (.node 6564241149449 [1,6,9,11,9,9,1,1,14,15] 0
            (.node 6564241149448 [1,6,9,11,9,9,1,1,14,14] 0
              .empty
              .empty)
            (.node 6564241149495 [1,6,9,11,9,9,1,1,17,4] 0
              .empty
              .empty)))
        (.node 6568675194752 [1,6,14,10,14,4,1,11,14,4] 0
          (.node 6568675194347 [1,6,14,10,14,4,1,10,11,17] 0
            (.node 6564241149500 [1,6,9,11,9,9,1,1,17,9] 0
              .empty
              .empty)
            (.node 6568675194370 [1,6,14,10,14,4,1,10,13,2] 0
              .empty
              .empty))
          (.node 6568675194800 [1,6,14,10,14,4,1,11,16,14] 0
            (.node 6568675194753 [1,6,14,10,14,4,1,11,14,5] 0
              .empty
              .empty)
            (.node 6568675194801 [1,6,14,10,14,4,1,11,16,15] 0
              .empty
              .empty)))))
    (.node 7854733157615 [5,6,9,5,18,18,6,2,9,10] 2
      (.node 6568675842809 [1,6,14,10,14,9,1,1,17,9] 0
        (.node 6568675842757 [1,6,14,10,14,9,1,1,14,14] 0
          (.node 6568675842663 [1,6,14,10,14,9,1,1,9,15] 0
            (.node 6568675842375 [1,6,14,10,14,9,1,0,13,12] 0
              .empty
              .empty)
            (.node 6568675842664 [1,6,14,10,14,9,1,1,9,16] 0
              .empty
              .empty))
          (.node 6568675842804 [1,6,14,10,14,9,1,1,17,4] 0
            (.node 6568675842758 [1,6,14,10,14,9,1,1,14,15] 0
              .empty
              .empty)
            (.node 6568675842805 [1,6,14,10,14,9,1,1,17,5] 0
              .empty
              .empty)))
        (.node 7005390389928 [2,13,9,2,9,9,3,3,9,12] 1
          (.node 7005390389161 [2,13,9,2,9,9,3,1,7,5] 1
            (.node 7005390389114 [2,13,9,2,9,9,3,1,4,15] 1
              .empty
              .empty)
            (.node 7005390389926 [2,13,9,2,9,9,3,3,9,10] 1
              .empty
              .empty))
          (.node 7005390390021 [2,13,9,2,9,9,3,3,14,10] 1
            (.node 7005390390020 [2,13,9,2,9,9,3,3,14,9] 1
              .empty
              .empty)
            (.node 7005390390023 [2,13,9,2,9,9,3,3,14,12] 1
              .empty
              .empty))))
      (.node 9578397588531 [10,12,18,11,17,17,13,5,18,1] 0
        (.node 7854733159411 [5,6,9,5,18,18,6,7,9,1] 2
          (.node 7854733157710 [5,6,9,5,18,18,6,2,14,10] 2
            (.node 7854733157616 [5,6,9,5,18,18,6,2,9,11] 2
              .empty
              .empty)
            (.node 7854733159410 [5,6,9,5,18,18,6,7,9,0] 2
              .empty
              .empty))
          (.node 9578397588360 [10,12,18,11,17,17,13,5,9,1] 3
            (.node 7854733159415 [5,6,9,5,18,18,6,7,9,5] 2
              .empty
              .empty)
            (.node 9578397588361 [10,12,18,11,17,17,13,5,9,2] 3
              .empty
              .empty)))
        (.node 9578397591780 [10,12,18,11,17,17,13,14,18,1] 3
          (.node 9578397588540 [10,12,18,11,17,17,13,5,18,10] 0
            (.node 9578397588532 [10,12,18,11,17,17,13,5,18,2] 0
              .empty
              .empty)
            (.node 9578397588541 [10,12,18,11,17,17,13,5,18,11] 0
              .empty
              .empty))
          (.node 9578397591789 [10,12,18,11,17,17,13,14,18,10] 3
            (.node 9578397591781 [10,12,18,11,17,17,13,14,18,2] 3
              .empty
              .empty)
            (.node 9578397591790 [10,12,18,11,17,17,13,14,18,11] 3
              .empty
              .empty))))))

private def initialWords : List Word :=
  [
    [10,12,18,11,17,17,13,5,9,1],
    [10,12,18,11,17,17,13,5,9,2],
    [10,12,18,11,17,17,13,5,18,1],
    [10,12,18,11,17,17,13,5,18,2],
    [10,12,18,11,17,17,13,5,18,10],
    [10,12,18,11,17,17,13,5,18,11],
    [10,12,18,11,17,17,13,14,18,1],
    [10,12,18,11,17,17,13,14,18,2],
    [10,12,18,11,17,17,13,14,18,10],
    [10,12,18,11,17,17,13,14,18,11]]

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 10) := by
  unfold CheckedRows
  decide

private theorem initials :
    initialWords.all (checkInitial rankTree 3) = true := by
  decide

theorem thirteen_seven_tenth_paths_bound
    (n a b c : Nat) (q : List Nat)
    (choice : ((a=5 ∧ b=9 ∧ (c=1 ∨ c=2)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=1 ∨ c=2 ∨ c=10 ∨ c=11))))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,a,b,c] q) : n≤3 := by
  have member : [10,12,18,11,17,17,13,a,b,c] ∈ initialWords := by
    rcases choice with ⟨rfl,rfl,rfl | rfl⟩ |
      ⟨rfl | rfl,rfl,rfl | rfl | rfl | rfl⟩ <;> decide
  have selected := List.all_eq_true.mp initials
    [10,12,18,11,17,17,13,a,b,c] member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound.thirteen_seven_tenth_paths_bound

end P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound

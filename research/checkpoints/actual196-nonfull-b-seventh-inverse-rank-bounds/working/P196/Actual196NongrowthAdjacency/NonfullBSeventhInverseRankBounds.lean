import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Complete original seven-column inverse restrictions for the same selected
NonfullB source. No capped inverse frontier enters the certificate.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds

open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def rankTree : RankTree :=
  (.node 1401345322 [10,14,18,0,9,18,18] 0
  (.node 1021326397 [2,13,9,0,1,18,17] 5
    (.node 957015872 [1,6,9,10,0,9,8] 0
      (.node 954876088 [1,5,12,2,1,2,4] 0
        (.node 954555346 [1,5,9,12,5,12,1] 0
          (.node 954555300 [1,5,9,12,5,9,12] 0
            (.node 954555297 [1,5,9,12,5,9,9] 0
              .empty
              .empty)
            (.node 954555302 [1,5,9,12,5,9,14] 0
              .empty
              .empty))
          (.node 954555397 [1,5,9,12,5,14,14] 0
            (.node 954555394 [1,5,9,12,5,14,11] 0
              .empty
              .empty)
            .empty))
        (.node 955203740 [1,5,14,11,15,14,1] 0
          (.node 955203693 [1,5,14,11,15,11,11] 0
            (.node 954876091 [1,5,12,2,1,2,7] 0
              .empty
              .empty)
            .empty)
          (.node 955203748 [1,5,14,11,15,14,9] 0
            (.node 955203743 [1,5,14,11,15,14,4] 0
              .empty
              .empty)
            .empty)))
      (.node 1016405422 [2,11,9,4,12,9,4] 1
        (.node 1015756976 [2,11,4,5,2,4,9] 1
          (.node 957664219 [1,6,14,9,10,8,18] 4
            (.node 957015873 [1,6,9,10,0,9,9] 0
              .empty
              .empty)
            .empty)
          (.node 1016405327 [2,11,9,4,12,4,4] 1
            (.node 1015756981 [2,11,4,5,2,4,14] 1
              .empty
              .empty)
            .empty))
        (.node 1020678392 [2,13,4,0,11,18,7] 0
          (.node 1020678391 [2,13,4,0,11,18,6] 0
            (.node 1016405427 [2,11,9,4,12,9,9] 1
              .empty
              .empty)
            .empty)
          (.node 1021326396 [2,13,9,0,1,18,16] 5
            (.node 1020678393 [2,13,4,0,11,18,8] 0
              .empty
              .empty)
            .empty))))
    (.node 1396406052 [10,12,18,2,7,15,7] 7
      (.node 1145138908 [5,6,9,1,3,17,16] 6
        (.node 1145138905 [5,6,9,1,3,17,13] 6
          (.node 1135296445 [5,2,9,10,4,9,9] 2
            (.node 1021326398 [2,13,9,0,1,18,18] 1
              .empty
              .empty)
            .empty)
          (.node 1145138907 [5,6,9,1,3,17,15] 6
            (.node 1145138906 [5,6,9,1,3,17,14] 6
              .empty
              .empty)
            .empty))
        (.node 1377887542 [10,5,9,0,9,18,18] 3
          (.node 1145138910 [5,6,9,1,3,17,18] 2
            (.node 1145138909 [5,6,9,1,3,17,17] 2
              .empty
              .empty)
            .empty)
          (.node 1396405874 [10,12,18,2,7,6,0] 0
            (.node 1379060431 [10,5,18,0,9,18,18] 0
              .empty
              .empty)
            .empty)))
      (.node 1396406058 [10,12,18,2,7,15,13] 7
        (.node 1396406055 [10,12,18,2,7,15,10] 7
          (.node 1396406054 [10,12,18,2,7,15,9] 7
            (.node 1396406053 [10,12,18,2,7,15,8] 7
              .empty
              .empty)
            .empty)
          (.node 1396406057 [10,12,18,2,7,15,12] 7
            (.node 1396406056 [10,12,18,2,7,15,11] 7
              .empty
              .empty)
            .empty))
        (.node 1396406061 [10,12,18,2,7,15,16] 3
          (.node 1396406060 [10,12,18,2,7,15,15] 3
            (.node 1396406059 [10,12,18,2,7,15,14] 7
              .empty
              .empty)
            .empty)
          (.node 1396406063 [10,12,18,2,7,15,18] 3
            (.node 1396406062 [10,12,18,2,7,15,17] 3
              .empty
              .empty)
            .empty)))))
  (.node 1456041538 [11,18,0,13,17,1,3] 0
    (.node 1455979978 [11,18,0,4,17,10,3] 0
      (.node 1455976738 [11,18,0,4,8,10,12] 0
        (.node 1455976572 [11,18,0,4,8,1,17] 0
          (.node 1455976563 [11,18,0,4,8,1,8] 0
            (.node 1455976558 [11,18,0,4,8,1,3] 0
              .empty
              .empty)
            (.node 1455976567 [11,18,0,4,8,1,12] 0
              .empty
              .empty))
          (.node 1455976734 [11,18,0,4,8,10,8] 0
            (.node 1455976729 [11,18,0,4,8,10,3] 0
              .empty
              .empty)
            .empty))
        (.node 1455979812 [11,18,0,4,17,1,8] 0
          (.node 1455979807 [11,18,0,4,17,1,3] 0
            (.node 1455976743 [11,18,0,4,8,10,17] 0
              .empty
              .empty)
            .empty)
          (.node 1455979821 [11,18,0,4,17,1,17] 0
            (.node 1455979816 [11,18,0,4,17,1,12] 0
              .empty
              .empty)
            .empty)))
      (.node 1456038298 [11,18,0,13,8,1,12] 0
        (.node 1455979992 [11,18,0,4,17,10,17] 0
          (.node 1455979987 [11,18,0,4,17,10,12] 0
            (.node 1455979983 [11,18,0,4,17,10,8] 0
              .empty
              .empty)
            .empty)
          (.node 1456038294 [11,18,0,13,8,1,8] 0
            (.node 1456038289 [11,18,0,13,8,1,3] 0
              .empty
              .empty)
            .empty))
        (.node 1456038465 [11,18,0,13,8,10,8] 0
          (.node 1456038460 [11,18,0,13,8,10,3] 0
            (.node 1456038303 [11,18,0,13,8,1,17] 0
              .empty
              .empty)
            .empty)
          (.node 1456038474 [11,18,0,13,8,10,17] 0
            (.node 1456038469 [11,18,0,13,8,10,12] 0
              .empty
              .empty)
            .empty))))
    (.node 1457211349 [11,18,9,13,8,10,3] 0
      (.node 1456041718 [11,18,0,13,17,10,12] 0
        (.node 1456041552 [11,18,0,13,17,1,17] 0
          (.node 1456041547 [11,18,0,13,17,1,12] 0
            (.node 1456041543 [11,18,0,13,17,1,8] 0
              .empty
              .empty)
            .empty)
          (.node 1456041714 [11,18,0,13,17,10,8] 0
            (.node 1456041709 [11,18,0,13,17,10,3] 0
              .empty
              .empty)
            .empty))
        (.node 1457211183 [11,18,9,13,8,1,8] 0
          (.node 1457211178 [11,18,9,13,8,1,3] 0
            (.node 1456041723 [11,18,0,13,17,10,17] 0
              .empty
              .empty)
            .empty)
          (.node 1457211192 [11,18,9,13,8,1,17] 0
            (.node 1457211187 [11,18,9,13,8,1,12] 0
              .empty
              .empty)
            .empty)))
      (.node 1457214436 [11,18,9,13,17,1,12] 0
        (.node 1457211363 [11,18,9,13,8,10,17] 0
          (.node 1457211358 [11,18,9,13,8,10,12] 0
            (.node 1457211354 [11,18,9,13,8,10,8] 0
              .empty
              .empty)
            .empty)
          (.node 1457214432 [11,18,9,13,17,1,8] 0
            (.node 1457214427 [11,18,9,13,17,1,3] 0
              .empty
              .empty)
            .empty))
        (.node 1457214603 [11,18,9,13,17,10,8] 0
          (.node 1457214598 [11,18,9,13,17,10,3] 0
            (.node 1457214441 [11,18,9,13,17,1,17] 0
              .empty
              .empty)
            .empty)
          (.node 1457214612 [11,18,9,13,17,10,17] 0
            (.node 1457214607 [11,18,9,13,17,10,12] 0
              .empty
              .empty)
            .empty))))))

private theorem all_rows_checked : CheckedRows rankTree (fastLongPred 7) := by
  unfold CheckedRows
  decide

private theorem six_zero_initial :
    checkInitial rankTree 0 [10,12,18,2,7,6,0] = true := by
  decide

private theorem fifteen_large_initials :
    ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat).all
      (fun a => checkInitial rankTree 7 [10,12,18,2,7,15,a]) = true := by
  decide

theorem two_seven_six_zero_paths_bound
    (n : Nat) (q : List Nat)
    (path : BackPath (LongEdge 7) n [10,12,18,2,7,6,0] q) : n≤0 := by
  exact checked_long_path_bound
    (checkedRows_fast_to_long all_rows_checked) path six_zero_initial

theorem two_seven_fifteen_large_seventh_paths_bound
    (n a : Nat) (q : List Nat) (range : 7≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [10,12,18,2,7,15,a] q) : n≤7 := by
  have member : a ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have selected := List.all_eq_true.mp fifteen_large_initials a member
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

end P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds

#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds.two_seven_six_zero_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds.two_seven_fifteen_large_seventh_paths_bound

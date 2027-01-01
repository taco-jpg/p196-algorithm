import P196.Agent104P620Witness.Agent124PrefixK

/-!
Exact complete-inverse rank certificate for fourth-column restrictions of the
retained fresh14 source. The generated data is untrusted; CheckedRows checks
every predecessor returned by the original fastLongPred, whose original
completeness theorem transfers the result to LongEdge.
The actual196 attachment uses the original width-generic ancestry theorem,
checks every original short word, transports the SAME supplied canonical row,
and checks all seven possible early endpoints. No long-width assumption is lost.
-/

namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open OverflowCarryNormalization NormalizationBridge
open SevenColumn SevenColumn.Certificate Agent124.PrefixK

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private def rankTree : RankTree :=
  (.node 215343 [12,7,9,16] 3
  (.node 172841 [6,3,14,17] 2
    (.node 154793 [3,10,15,0] 1
      (.node 142750 [1,15,8,3] 0
        (.node 142728 [1,15,7,0] 0
          (.node 141135 [1,10,18,3] 0
            (.node 141112 [1,10,16,18] 0
              .empty
              .empty)
            .empty)
          (.node 142729 [1,15,7,1] 0
            .empty
            .empty))
        (.node 151543 [3,1,14,18] 1
          (.node 142751 [1,15,8,4] 0
            .empty
            .empty)
          (.node 151590 [3,1,17,8] 1
            .empty
            .empty)))
      (.node 154837 [3,10,17,6] 4
        (.node 154795 [3,10,15,2] 1
          (.node 154794 [3,10,15,1] 1
            .empty
            .empty)
          (.node 154796 [3,10,15,3] 1
            .empty
            .empty))
        (.node 154839 [3,10,17,8] 4
          (.node 154838 [3,10,17,7] 4
            .empty
            .empty)
          (.node 172747 [6,3,9,18] 2
            .empty
            .empty))))
    (.node 178911 [7,1,11,7] 2
      (.node 178907 [7,1,11,3] 2
        (.node 178905 [7,1,11,1] 2
          (.node 178904 [7,1,11,0] 0
            (.node 172842 [6,3,14,18] 2
              .empty
              .empty)
            .empty)
          (.node 178906 [7,1,11,2] 2
            .empty
            .empty))
        (.node 178909 [7,1,11,5] 2
          (.node 178908 [7,1,11,4] 2
            .empty
            .empty)
          (.node 178910 [7,1,11,6] 2
            .empty
            .empty)))
      (.node 178995 [7,1,15,15] 5
        (.node 178993 [7,1,15,13] 5
          (.node 178912 [7,1,11,8] 2
            .empty
            .empty)
          (.node 178994 [7,1,15,14] 5
            .empty
            .empty))
        (.node 178997 [7,1,15,17] 5
          (.node 178996 [7,1,15,16] 5
            .empty
            .empty)
          (.node 178998 [7,1,15,18] 5
            .empty
            .empty)))))
  (.node 227483 [14,3,2,15] 3
    (.node 227474 [14,3,2,6] 3
      (.node 227470 [14,3,2,2] 1
        (.node 227468 [14,3,2,0] 0
          (.node 215345 [12,7,9,18] 3
            (.node 215344 [12,7,9,17] 3
              .empty
              .empty)
            .empty)
          (.node 227469 [14,3,2,1] 1
            .empty
            .empty))
        (.node 227472 [14,3,2,4] 3
          (.node 227471 [14,3,2,3] 3
            .empty
            .empty)
          (.node 227473 [14,3,2,5] 3
            .empty
            .empty)))
      (.node 227479 [14,3,2,11] 3
        (.node 227476 [14,3,2,8] 3
          (.node 227475 [14,3,2,7] 3
            .empty
            .empty)
          (.node 227478 [14,3,2,10] 3
            .empty
            .empty))
        (.node 227481 [14,3,2,13] 3
          (.node 227480 [14,3,2,12] 3
            .empty
            .empty)
          (.node 227482 [14,3,2,14] 3
            .empty
            .empty))))
    (.node 227650 [14,3,11,11] 6
      (.node 227646 [14,3,11,7] 6
        (.node 227485 [14,3,2,17] 3
          (.node 227484 [14,3,2,16] 3
            .empty
            .empty)
          (.node 227486 [14,3,2,18] 3
            .empty
            .empty))
        (.node 227648 [14,3,11,9] 6
          (.node 227647 [14,3,11,8] 6
            .empty
            .empty)
          (.node 227649 [14,3,11,10] 6
            .empty
            .empty)))
      (.node 227654 [14,3,11,15] 6
        (.node 227652 [14,3,11,13] 6
          (.node 227651 [14,3,11,12] 6
            .empty
            .empty)
          (.node 227653 [14,3,11,14] 6
            .empty
            .empty))
        (.node 227656 [14,3,11,17] 6
          (.node 227655 [14,3,11,16] 6
            .empty
            .empty)
          (.node 227657 [14,3,11,18] 6
            .empty
            .empty))))))

private theorem all_rows_checked :
    CheckedRows rankTree (fastLongPred 4) := by
  unfold CheckedRows
  decide

private theorem two_initials_checked :
    (List.range 19).all (fun a =>
      if a=9 then true else checkInitial rankTree 3 [14,3,2,a]) = true := by
  decide

private theorem eleven_initials_checked :
    (List.range 19).all (fun a =>
      if 7≤a then checkInitial rankTree 6 [14,3,11,a] else true) = true := by
  decide


private theorem all_ranks_small :
    rankTree.All (fun _ r => r≤6) := by
  decide

private theorem short_rows_checked :
    ShortDescentK 4 rankTree := by
  apply shortDescentK_of_all
  decide

private theorem initialCanonical : Canonical 196 DecimalWidthGrowth.digits196 3 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  have he : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases he with rfl | rfl | rfl <;> decide

private def initialPair : Nat → Nat :=
  columnSum DecimalWidthGrowth.digits196 3

private theorem early_unranked :
    (List.range 7).all (fun t =>
      decide (lookup rankTree
        (projectK 4 (iterPairs initialPair 3 t).2
          (iterPairs initialPair 3 t).1) = none)) = true := by
  decide

private theorem supplied_actual_not_ranked
    (t W : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (r : Nat)
    (found : lookup rankTree (wordPrefix (columnSum d W) 4) = some r) : False := by
  have initialAdmissible : Admissible 3 initialPair :=
    canonical_admissible 196 DecimalWidthGrowth.digits196 3
      initialCanonical
  obtain ⟨e, represented, representation⟩ :=
    iterPairs_representation 196 DecimalWidthGrowth.digits196 initialPair 3 t
      initialCanonical (fun _ _ => rfl)
  have width : (iterPairs initialPair 3 t).1 = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) e (iterPairs initialPair 3 t).1 represented).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 t) d W can)
  have sameCanonical : Canonical (orbit 196 t) e W := by
    simpa only [width] using represented
  have digits : ∀ i, i<W → d i=e i :=
    value_injective d e W can.2.1 sameCanonical.2.1
      (can.2.2.2.trans sameCanonical.2.2.2.symm)
  have columns : ∀ i, i<W →
      columnSum d W i=(iterPairs initialPair 3 t).2 i := by
    intro i hi
    have same : columnSum d W i=columnSum e W i := by
      unfold columnSum reflected
      rw [digits i hi, digits (W-1-i) (by omega)]
    have representedColumn := representation i (by simpa only [width] using hi)
    exact same.trans (by simpa only [width] using representedColumn)
  have endpoint :
      projectK 4 (iterPairs initialPair 3 t).2 (iterPairs initialPair 3 t).1 =
        wordPrefix (columnSum d W) 4 := by
    rw [width]
    exact (projectK_congr 4 (columnSum d W)
      (iterPairs initialPair 3 t).2 W columns).symm.trans
      (projectK_long 4 (columnSum d W) W room)
  have actualFound :
      lookup rankTree
        (projectK 4 (iterPairs initialPair 3 t).2
          (iterPairs initialPair 3 t).1) = some r := by
    rw [endpoint]
    exact found
  have clockBound :=
    actual_iterPairs_rank_k (by decide : 0<4)
      (checkedRows_fast_to_long all_rows_checked) short_rows_checked
      initialPair 3 initialAdmissible t actualFound
  have rankBound : r≤6 := lookup_all all_ranks_small found
  have early := List.all_eq_true.mp early_unranked t
    (List.mem_range.mpr (by omega : t<7))
  have absent :
      lookup rankTree
        (projectK 4 (iterPairs initialPair 3 t).2
          (iterPairs initialPair 3 t).1) = none :=
    of_decide_eq_true early
  rw [absent] at actualFound
  cases actualFound

private theorem supplied_fourth_bounded
    (t W a : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (v : Nat)
    (word : wordPrefix (columnSum d W) 4=[14,3,v,a]) : a<19 := by
  have fourth : columnSum d W 3=a := by
    have h := congrArg (fun p : List Nat => p.getD 3 0) word
    simpa [wordPrefix, segment] using h
  have bound := (canonical_admissible (orbit 196 t) d W can).2.2.1 3 (by omega)
  rw [fourth] at bound
  omega

theorem fourteen_three_two_fourth_paths_bound
    (n a : Nat) (q : List Nat)
    (aBound : a<19) (nonNine : a≠9)
    (path : BackPath (LongEdge 4) n [14,3,2,a] q) : n≤3 := by
  have initial := List.all_eq_true.mp two_initials_checked a
    (List.mem_range.mpr aBound)
  have selected : checkInitial rankTree 3 [14,3,2,a] = true := by
    simpa only [if_neg nonNine] using initial
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected

theorem fourteen_three_eleven_fourth_paths_bound
    (n a : Nat) (q : List Nat)
    (aBound : a<19) (large : 7≤a)
    (path : BackPath (LongEdge 4) n [14,3,11,a] q) : n≤6 := by
  have initial := List.all_eq_true.mp eleven_initials_checked a
    (List.mem_range.mpr aBound)
  have selected : checkInitial rankTree 6 [14,3,11,a] = true := by
    simpa only [if_pos large] using initial
  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected


theorem actual_fourteen_three_two_fourth_nine
    (t W a : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,2,a]) : a=9 := by
  apply Classical.byContradiction
  intro nonNine
  have aBound := supplied_fourth_bounded t W a d room can 2 word
  have initial := List.all_eq_true.mp two_initials_checked a
    (List.mem_range.mpr aBound)
  have selected : checkInitial rankTree 3 [14,3,2,a] = true := by
    simpa only [if_neg nonNine] using initial
  obtain ⟨r, found, _⟩ := checkInitial_sound selected
  exact supplied_actual_not_ranked t W d room can r
    (by simpa only [word] using found)

theorem actual_fourteen_three_eleven_fourth_small
    (t W a : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,11,a]) : a≤6 := by
  apply Classical.byContradiction
  intro notSmall
  have large : 7≤a := by omega
  have aBound := supplied_fourth_bounded t W a d room can 11 word
  have initial := List.all_eq_true.mp eleven_initials_checked a
    (List.mem_range.mpr aBound)
  have selected : checkInitial rankTree 6 [14,3,11,a] = true := by
    simpa only [if_pos large] using initial
  obtain ⟨r, found, _⟩ := checkInitial_sound selected
  exact supplied_actual_not_ranked t W d room can r
    (by simpa only [word] using found)

end P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.fourteen_three_two_fourth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.fourteen_three_eleven_fourth_paths_bound

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.actual_fourteen_three_two_fourth_nine
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.actual_fourteen_three_eleven_fourth_small

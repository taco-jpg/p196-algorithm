import P196.Agent104P620Witness.FastRowsBase
import P196.Agent104P620Witness.ActualPrefix

/-!
Explicit width-three backward paths for the two retained fresh14/i2 source
prefixes. Every edge is a constructor witness in the original LongCompatible
relation, including each growing terminal reverse carry. The original
backPath_rank theorem rules out a complete finite rank certificate for these
prefixes. No full-word realizability or actual196 recurrence is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open SevenColumn SevenColumn.Certificate

private theorem edge_two_first : LongEdge 3 [14,3,2] [7,1,11] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_eleven_first : LongEdge 3 [14,3,11] [7,1,15] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_two_second : LongEdge 3 [7,1,11] [3,10,15] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_eleven_second : LongEdge 3 [7,1,15] [3,10,17] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_two_third : LongEdge 3 [3,10,15] [12,7,8] := by
  refine ⟨rfl, LongCompatible.overflow (by decide) (by decide) (by decide) ?_⟩
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact OverflowTail.nil ⟨0, by decide, by decide⟩

private theorem edge_eleven_third : LongEdge 3 [3,10,17] [12,7,9] := by
  refine ⟨rfl, LongCompatible.overflow (by decide) (by decide) (by decide) ?_⟩
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact OverflowTail.nil ⟨1, by decide, by decide⟩

private theorem edge_two_fourth : LongEdge 3 [12,7,8] [6,3,14] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_eleven_fourth : LongEdge 3 [12,7,9] [6,3,14] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_01 : LongEdge 3 [6,3,14] [3,1,17] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_02 : LongEdge 3 [3,1,17] [1,10,18] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_03 : LongEdge 3 [1,10,18] [10,18,18] := by
  refine ⟨rfl, LongCompatible.overflow (by decide) (by decide) (by decide) ?_⟩
  refine OverflowTail.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact OverflowTail.nil ⟨1, by decide, by decide⟩

private theorem edge_common_04 : LongEdge 3 [10,18,18] [5,9,9] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_05 : LongEdge 3 [5,9,9] [2,14,14] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_06 : LongEdge 3 [2,14,14] [1,7,7] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_07 : LongEdge 3 [1,7,7] [10,6,1] := by
  refine ⟨rfl, LongCompatible.overflow (by decide) (by decide) (by decide) ?_⟩
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact OverflowTail.nil ⟨0, by decide, by decide⟩

private theorem edge_common_08 : LongEdge 3 [10,6,1] [5,3,0] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_09 : LongEdge 3 [5,3,0] [2,11,9] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_10 : LongEdge 3 [2,11,9] [1,5,9] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_11 : LongEdge 3 [1,5,9] [10,4,5] := by
  refine ⟨rfl, LongCompatible.overflow (by decide) (by decide) (by decide) ?_⟩
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact OverflowTail.nil ⟨0, by decide, by decide⟩

private theorem edge_common_12 : LongEdge 3 [10,4,5] [5,2,2] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_13 : LongEdge 3 [5,2,2] [2,11,0] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_common_14 : LongEdge 3 [2,11,0] [1,5,10] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_cycle_01 : LongEdge 3 [1,5,10] [10,4,6] := by
  refine ⟨rfl, LongCompatible.overflow (by decide) (by decide) (by decide) ?_⟩
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine OverflowTail.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact OverflowTail.nil ⟨0, by decide, by decide⟩

private theorem edge_cycle_02 : LongEdge 3 [10,4,6] [5,2,3] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_cycle_03 : LongEdge 3 [5,2,3] [2,11,1] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem edge_cycle_04 : LongEdge 3 [2,11,1] [1,5,10] := by
  refine ⟨rfl, LongCompatible.noOverflow (by decide) ?_⟩
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.nil _ _

private theorem common_path :
    BackPath (LongEdge 3) 14 [6,3,14] [1,5,10] := by
  exact BackPath.step edge_common_01 (BackPath.step edge_common_02 (BackPath.step edge_common_03 (BackPath.step edge_common_04 (BackPath.step edge_common_05 (BackPath.step edge_common_06 (BackPath.step edge_common_07 (BackPath.step edge_common_08 (BackPath.step edge_common_09 (BackPath.step edge_common_10 (BackPath.step edge_common_11 (BackPath.step edge_common_12 (BackPath.step edge_common_13 (BackPath.step edge_common_14 (BackPath.refl [1,5,10]))))))))))))))

theorem one_five_ten_cycle :
    BackPath (LongEdge 3) 4 [1,5,10] [1,5,10] := by
  exact BackPath.step edge_cycle_01 (BackPath.step edge_cycle_02 (BackPath.step edge_cycle_03 (BackPath.step edge_cycle_04 (BackPath.refl [1,5,10]))))

theorem fourteen_three_two_reaches_cycle :
    BackPath (LongEdge 3) 18 [14,3,2] [1,5,10] := by
  exact BackPath.step edge_two_first (BackPath.step edge_two_second (BackPath.step edge_two_third (BackPath.step edge_two_fourth (common_path))))

theorem fourteen_three_eleven_reaches_cycle :
    BackPath (LongEdge 3) 18 [14,3,11] [1,5,10] := by
  exact BackPath.step edge_eleven_first (BackPath.step edge_eleven_second (BackPath.step edge_eleven_third (BackPath.step edge_eleven_fourth (common_path))))

private theorem cycle_unrankable (tree : RankTree)
    (checked : CheckedRows tree (longPred 3)) :
    lookup tree [1,5,10] = none := by
  cases found : lookup tree [1,5,10] with
  | none => rfl
  | some r =>
      obtain ⟨s, terminalRank, bound⟩ :=
        backPath_rank checked (fun _ _ edge => longPred_complete edge)
          one_five_ten_cycle found
      have sameRank : r = s := Option.some.inj (found.symm.trans terminalRank)
      omega

private theorem reaches_cycle_unrankable {n : Nat} {p : List Nat}
    (path : BackPath (LongEdge 3) n p [1,5,10])
    (tree : RankTree) (checked : CheckedRows tree (longPred 3)) :
    lookup tree p = none := by
  cases found : lookup tree p with
  | none => rfl
  | some r =>
      obtain ⟨s, terminalRank, _⟩ :=
        backPath_rank checked (fun _ _ edge => longPred_complete edge) path found
      have absent := cycle_unrankable tree checked
      rw [absent] at terminalRank
      cases terminalRank

theorem fourteen_three_i2_no_checked_rank (tree : RankTree)
    (checked : CheckedRows tree (longPred 3)) :
    lookup tree [14,3,2] = none ∧ lookup tree [14,3,11] = none := by
  exact ⟨reaches_cycle_unrankable fourteen_three_two_reaches_cycle tree checked,
    reaches_cycle_unrankable fourteen_three_eleven_reaches_cycle tree checked⟩

theorem fourteen_three_i2_no_fast_checked_rank (tree : RankTree)
    (checked : CheckedRows tree (fastLongPred 3)) :
    lookup tree [14,3,2] = none ∧ lookup tree [14,3,11] = none := by
  exact fourteen_three_i2_no_checked_rank tree (checkedRows_fast_to_long checked)

theorem same_actual_i2_prefix_three_unrankable
    (t K r : Nat) (d : Nat → Nat)
    (room : 5≤K) (bit : r<2)
    (can : Canonical (orbit 196 t) d K)
    (word : wordPrefix (columnSum d K) 3=[14,3,2+9*r])
    (tree : RankTree) (checked : CheckedRows tree (fastLongPred 3)) :
    Canonical (orbit 196 t) d K ∧ 5≤K ∧ r<2 ∧
      wordPrefix (columnSum d K) 3=[14,3,2+9*r] ∧
      lookup tree (wordPrefix (columnSum d K) 3) = none := by
  refine ⟨can, room, bit, word, ?_⟩
  rw [word]
  have selected := fourteen_three_i2_no_fast_checked_rank tree checked
  have alternatives : r=0 ∨ r=1 := by omega
  rcases alternatives with zero | one
  · rw [zero]
    exact selected.1
  · rw [one]
    exact selected.2

end P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.one_five_ten_cycle
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_two_reaches_cycle
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_eleven_reaches_cycle
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_i2_no_checked_rank
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_i2_no_fast_checked_rank
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.same_actual_i2_prefix_three_unrankable

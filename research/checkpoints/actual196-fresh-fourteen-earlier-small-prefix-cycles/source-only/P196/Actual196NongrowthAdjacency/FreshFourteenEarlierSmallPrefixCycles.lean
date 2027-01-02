import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
The held four-column inverse diagnostic contains this finite existentially
closed set. Every selected edge is checked against the original fast inverse
and transferred through its original soundness theorem to LongEdge.
This gives arbitrary backward PREFIX paths, not a physical reverse-add orbit,
a safe language, or a counterexample to P196.
No accepted Native237 row is recomputed.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles

open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def cycleWords : List Word :=
  [[7,1,15,12],
   [14,3,11,6],
   [5,8,5,8],
   [10,16,10,17],
   [12,7,9,14],
   [3,10,17,4],
   [7,1,15,10],
   [14,3,11,2],
   [5,8,5,4],
   [10,16,10,8],
   [1,8,8,9],
   [2,16,17,9],
   [5,13,16,0],
   [11,7,13,1],
   [2,9,11,5],
   [5,9,2,11],
   [10,18,5,3],
   [1,10,14,8],
   [3,1,9,18],
   [6,3,9,17],
   [12,7,9,15],
   [3,10,17,5]]

private theorem cycle_checked :
    cycleWords.all (fun p =>
      decide (p.length=4) &&
        (fastPrefixPredecessors p).any (fun q => decide (q ∈ cycleWords))) = true := by
  decide

private theorem cycle_has_predecessor
    (p : Word) (member : p ∈ cycleWords) :
    ∃ q, LongEdge 4 p q ∧ q ∈ cycleWords := by
  have checked := List.all_eq_true.mp cycle_checked p member
  have both := Bool.and_eq_true.mp checked
  have width : p.length=4 := of_decide_eq_true both.1
  obtain ⟨q, predecessor, retained⟩ := List.any_eq_true.mp both.2
  exact ⟨q, ⟨width, mem_fastPrefixPredecessors_iff.mp predecessor⟩,
    of_decide_eq_true retained⟩

private theorem cycle_paths
    (n : Nat) (p : Word) (member : p ∈ cycleWords) :
    ∃ q, q ∈ cycleWords ∧ BackPath (LongEdge 4) n p q := by
  induction n generalizing p with
  | zero =>
      exact ⟨p, member, BackPath.refl p⟩
  | succ n ih =>
      obtain ⟨q, edge, kept⟩ := cycle_has_predecessor p member
      obtain ⟨z, final, tail⟩ := ih q kept
      exact ⟨z, final, BackPath.step edge tail⟩

/-- Both surviving small second-earlier prefixes admit every inverse depth. -/
theorem three_ten_seventeen_small_arbitrary_back_paths
    (a n : Nat) (small : a=4 ∨ a=5) :
    ∃ q, BackPath (LongEdge 4) n [3,10,17,a] q := by
  have member : [3,10,17,a] ∈ cycleWords := by
    rcases small with rfl | rfl <;> decide
  obtain ⟨q, _, path⟩ := cycle_paths n [3,10,17,a] member
  exact ⟨q, path⟩

/-- No finite four-column inverse-depth bound can exclude these prefixes. -/
theorem three_ten_seventeen_small_no_finite_back_bound
    (a : Nat) (small : a=4 ∨ a=5) :
    ¬ ∃ bound : Nat, ∀ (n : Nat) (q : Word),
      BackPath (LongEdge 4) n [3,10,17,a] q → n≤bound := by
  intro ⟨bound, bounded⟩
  obtain ⟨q, path⟩ := three_ten_seventeen_small_arbitrary_back_paths
    a (bound+1) small
  have impossible := bounded (bound+1) q path
  omega

/-- The existing complete rank-tree method cannot rank either root. -/
theorem three_ten_seventeen_small_not_in_checked_rank_tree
    (a : Nat) (small : a=4 ∨ a=5)
    (tree : RankTree) (rank : Nat)
    (checked : CheckedRows tree (fastLongPred 4)) :
    lookup tree [3,10,17,a] ≠ some rank := by
  intro found
  obtain ⟨q, path⟩ := three_ten_seventeen_small_arbitrary_back_paths
    a (rank+1) small
  have tooLong : rank+1≤rank :=
    backPath_length_le (checkedRows_fast_to_long checked)
      (fun _ _ edge => longPred_complete edge) path found (Nat.le_refl rank)
  omega

#check @three_ten_seventeen_small_arbitrary_back_paths
#print axioms three_ten_seventeen_small_arbitrary_back_paths
#check @three_ten_seventeen_small_no_finite_back_bound
#print axioms three_ten_seventeen_small_no_finite_back_bound
#check @three_ten_seventeen_small_not_in_checked_rank_tree
#print axioms three_ten_seventeen_small_not_in_checked_rank_tree

end P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles
